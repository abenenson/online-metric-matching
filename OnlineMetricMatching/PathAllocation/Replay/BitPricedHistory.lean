module

public import OnlineMetricMatching.PathAllocation.Replay.BitPricing
public import OnlineMetricMatching.PathAllocation.Audit.History.BitProgram
public import OnlineMetricMatching.RunningTime.Bounds

/-!
# Bit prices for finite-word histories

`PricedHistory.of_history` attaches the command bills to the actual ports and
states of each prefix, including initialization and both arrival ticks.
`PricedHistory.polynomial` chooses one polynomial for all the resulting bills.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

variable {X : Type} [MetricSpace X] {k T L b R n : ℕ} {P : Program} {v : Fin k → X}
  {w : Fin T → Fin 2} {x : Fin n → X} {s t : State} {a : Fin n → ℕ}
  {p : Ports k T} {c : Cmd}

/-- Each syntax node reserves one control location, hence enough for a
counter at every enclosing loop even if no bodies execute. -/
def controlSlots : Cmd → ℕ
  | .op _ => 1
  | .seq c d | .branch _ c d => 1 + controlSlots c + controlSlots d
  | .loop _ c => 1 + controlSlots c

/-- The fixed program has hardwired successors. Its contribution to the
padding includes both syntax trees and the largest literal address. -/
def codeAllowance (P : Program) : ℕ :=
  1 + max (maxReg P.setup) (maxReg P.respond) + controlSlots P.setup + controlSlots P.respond

/-- Common capacity for both banks, input scans and the loop stack.
Signed arithmetic uses words of width `2 * R + 3` at capacity `R`. -/
def historyWidth (P : Program) (k T L b : ℕ) : ℕ :=
  codeAllowance P + k + T + L + b

/-- Raw data, before any arithmetic or clamping. Only the current row is available. -/
structure RawPorts (b : ℕ) (p : Ports k T) : Prop where
  sites : ∀ i j, Fits b (p.sites i j)
  current : ∀ q, p.current = some q → ∀ i, Fits b (q i)
  bits : ∀ i, p.tape i = 0 ∨ p.tape i = 1

theorem embed_bits (w : Fin T → Fin 2) (i : Fin T) :
    FairTape.embed w i = 0 ∨ FairTape.embed w i = 1 := by
  have h : (w i).val = 0 ∨ (w i).val = 1 := by omega
  rcases h with h | h <;> simp [FairTape.embed, h]

/-- A boundary state with a bounded draw cursor, request quota, clock and both banks. -/
structure Ready (k T L : ℕ) (s : State) : Prop where
  counters : s.Bounded k
  real : RealBound L s
  clock : s.ticks ≤ T

/-- Control ticks preserve both banks and the quota. -/
theorem Ready.tick (h : Ready k T L s) (ht : s.tick.ticks ≤ T) : Ready k T L s.tick :=
  ⟨h.counters.tick.bounded, h.real, ht⟩

/-- Receipt takes a tick and replaces the old allowance by exactly `k`. -/
theorem Ready.receipt (h : Ready k T L s) (ht : s.tick.ticks ≤ T) :
    Ready k T L { s.tick with remaining := k } :=
  ⟨⟨h.counters.tick.bounded.1, h.counters.tick.bounded.2.1, le_rfl⟩, h.real, ht⟩

mutual
  /-- Counter and height checks at every dispatch, including tests. -/
  inductive Covered (L : ℕ) (p : Ports k T) : Cmd → State → State → Prop where
    | op {o : Op} {s t : State} : o.apply p s.tick = some t → Bounded L o s t →
        Ready k T L s → Ready k T L s.tick → Advances k s t → Ready k T L t →
        Covered L p (.op o) s t
    | seq {c d : Cmd} {s u t : State} : Ready k T L s →
        Covered L p c s.tick u → Covered L p d u t →
        Covered L p (.seq c d) s t
    | yes {e : Test} {c d : Cmd} {s t : State} : e.holds s →
        Ready k T L s → Covered L p c s.tick t →
        Covered L p (.branch e c d) s t
    | no {e : Test} {c d : Cmd} {s t : State} : ¬e.holds s →
        Ready k T L s → Covered L p d s.tick t →
        Covered L p (.branch e c d) s t
    | loop {i : ℕ} {c : Cmd} {s t : State} : Ready k T L s →
        CoveredIter L p c (s.nat i) s.tick t →
        Covered L p (.loop i c) s t

  /-- The captured count is bounded independently of changes to its source register. -/
  inductive CoveredIter (L : ℕ) (p : Ports k T) : Cmd → ℕ → State → State → Prop where
    | zero {c : Cmd} {s : State} : Ready k T L s → CoveredIter L p c 0 s s
    | succ {c : Cmd} {n : ℕ} {s u t : State} : Ready k T L s → n + 1 ≤ k + T →
        Covered L p c s.tick u →
        CoveredIter L p c n u t → CoveredIter L p c (n + 1) s t
end

theorem Trace.ready_exit (h : Trace (Bounded L) p c s t) (hs : Ready k T L s)
    (ht : t.ticks ≤ T) : Ready k T L t :=
  ⟨(c.advances hs.counters h.run).bounded, h.real_bound hs.real, ht⟩

/-- Check the actual path independently of the price parameter. -/
theorem Trace.covered (h : Trace (Bounded L) p c s t) (hs : Ready k T L s)
    (ht : t.ticks ≤ T) : Covered L p c s t := by
  revert hs ht
  induction h using Trace.rec (motive_2 := fun a n u v _ ↦
      Ready k T L u → v.ticks ≤ T → n ≤ k + T → CoveredIter L p a n u v) with
  | @op o s t he hb =>
    intro hs ht
    have ha := o.advances hs.counters he
    exact .op he hb hs (hs.tick ((op_bounds he).1.ge.trans ht)) ha ⟨ha.bounded, hb.2.2, ht⟩
  | seq ha hd ia id =>
    intro hs ht
    have hu := hd.tick_mono.trans ht
    have hi := hs.tick (ha.tick_mono.trans hu)
    exact .seq hs (ia hi hu) (id (ha.ready_exit hi hu) ht)
  | yes he ha ih => exact fun hs ht ↦ .yes he hs (ih (hs.tick (ha.tick_mono.trans ht)) ht)
  | no he hd ih => exact fun hs ht ↦ .no he hs (ih (hs.tick (hd.tick_mono.trans ht)) ht)
  | @loop i c s t hi ih =>
    intro hs ht
    exact .loop hs (ih (hs.tick (hi.tick_mono.trans ht)) ht
      ((hs.counters.1 i).trans (Nat.add_le_add_left hs.clock k)))
  | zero hs _ _ => exact .zero hs
  | succ ha hd ia id hs ht hn =>
    have hu := hd.tick_mono.trans ht
    have hi := hs.tick (ha.tick_mono.trans hu)
    exact .succ hs hn (ia hi hu) (id (ha.ready_exit hi hu) ht (by omega))

/-- A bill retains its raw ports and complete control checks. -/
structure Invocation (L b R : ℕ) (p : Ports k T) (c : Cmd) (s t : State) (cost : ℕ) : Prop where
  ports : RawPorts b p
  entry : Ready k T L s
  path : Covered L p c s t
  exit : Ready k T L t
  charge : Priced k T L b R p c s t cost

theorem Trace.invocation (h : Trace (Bounded L) p c s t) (hp : RawPorts b p)
    (hs : Ready k T L s) (ht : t.ticks ≤ T) (hr : 1 + maxReg c + k + T + L + b ≤ R) :
    Invocation L b R p c s t ((t.ticks - s.ticks) * tickPrice R) := by
  have path := h.covered hs ht
  have out := h.ready_exit hs ht
  exact ⟨hp, hs, path, out, h.priced hs.counters.1 hs.real ht hr⟩

/-- An initialized word execution, with labels in the machine's newest-first order.
The first tick initializes the banks. Receipt and output cost one full tick each.
The answer read is register zero of the actual response endpoint. -/
inductive PricedHistory (L b R : ℕ) (P : Program) (v : Fin k → X) (w : Fin T → Fin 2) :
    {n : ℕ} → (Fin n → X) → State → (Fin n → ℕ) → ℕ → Prop where
  | setup {x : Fin 0 → X} {s : State} {cost : ℕ} :
      historyWidth P k T L b ≤ R →
      Invocation L b R ⟨fun i j ↦ dist (v i) (v j), none, FairTape.embed w⟩
        P.setup (initial k) s cost →
      PricedHistory L b R P v w x s Fin.elim0 (tickPrice R + cost)
  | arrive {n : ℕ} {x : Fin (n + 1) → X} {s t : State} {a : Fin n → ℕ} {pre cost : ℕ} :
      n + 1 ≤ k → PricedHistory L b R P v w (Fin.tail x) s a pre →
      Invocation L b R
        ⟨fun i j ↦ dist (v i) (v j), some (fun i ↦ dist (x 0) (v i)), FairTape.embed w⟩
        P.respond { s.tick with remaining := k } t cost →
      t.nat 0 ≤ k + T → Ready k T L t.tick →
      PricedHistory L b R P v w x t.tick (Fin.cons (t.nat 0) a)
        (pre + tickPrice R + cost + tickPrice R)

/-- Erasing the counter checks gives the original trace for rational replay. -/
theorem Covered.trace (h : Covered L p c s t) : Trace (Bounded L) p c s t := by
  induction h using Covered.rec (motive_2 := fun d m u z _ ↦ Iter (Bounded L) p d m u z) with
  | op he hb _ _ _ _ => exact .op he hb
  | seq _ _ _ ia id => exact .seq ia id
  | yes he _ _ ih => exact .yes he ih
  | no he _ _ ih => exact .no he ih
  | loop _ _ ih => exact .loop ih
  | zero _ => exact .zero
  | succ _ _ _ _ ia id => exact .succ ia id

/-- A bill alone recovers the history with the same word, state and answers. -/
theorem PricedHistory.history {price : ℕ} (h : PricedHistory L b R P v w x s a price) :
    History L P v (FairTape.embed w) x s a := by
  induction h with
  | setup _ inv => exact .setup inv.path.trace
  | arrive _ _ inv _ _ ih => exact .arrive ih inv.path.trace

/-- The actual prefix endpoint meets all bounds before any receipt. -/
theorem History.ready (h : History L P v (FairTape.embed w) x s a) (ht : s.ticks ≤ T) :
    Ready k T L s :=
  ⟨Program.run_bounded h.run, h.real_bound, ht⟩

private theorem setup_price {z : ℕ} (hz : 1 ≤ z) (r : ℕ) :
    z * r = r + (z - 1) * r := by
  calc
    _ = (1 + (z - 1)) * r := by rw [Nat.add_sub_of_le hz]
    _ = _ := by rw [add_mul, one_mul]

private theorem arrival_price {y z : ℕ} (hz : y + 1 ≤ z) (r : ℕ) :
    (z + 1) * r = y * r + r + (z - (y + 1)) * r + r := by
  have he : y * r + r = (y + 1) * r := (Nat.succ_mul y r).symm
  rw [he, ← add_mul, Nat.add_sub_of_le hz, add_mul, one_mul]

/-- Every prefix contributes its exact clock charge. The zero-request case
still pays for initialization and the whole setup command. -/
theorem PricedHistory.of_history (h : History L P v (FairTape.embed w) x s a)
    (hf : FitsInput b v x) (hn : n ≤ k) (ht : s.ticks ≤ T)
    (hR : historyWidth P k T L b ≤ R) :
    PricedHistory L b R P v w x s a (s.ticks * tickPrice R) ∧
      s.ticks * tickPrice R ≤ T * tickPrice R := by
  refine ⟨?_, Nat.mul_le_mul_right _ ht⟩
  induction h with
  | @setup x s tr =>
    have hi : Ready k T L (initial k) :=
      ⟨initial_bounded k, fun _ ↦ Fits.zero.mono (Nat.zero_le _), tr.tick_mono.trans ht⟩
    have hp : RawPorts b (⟨fun i j ↦ dist (v i) (v j), none, FairTape.embed w⟩ : Ports k T) :=
      ⟨hf.1, by simp, embed_bits w⟩
    have bill := tr.invocation hp hi ht (R := R) (by unfold historyWidth codeAllowance at hR; omega)
    rw [setup_price (show 1 ≤ s.ticks from tr.tick_mono)]
    exact .setup hR bill
  | @arrive n x s t a prev tr ih =>
    have hout : t.ticks ≤ T := (Nat.le_succ _).trans ht
    have hreceipt : s.tick.ticks ≤ T := tr.tick_mono.trans hout
    have hs : s.ticks ≤ T := (Nat.le_succ _).trans hreceipt
    have tail : FitsInput b v (Fin.tail x) := ⟨hf.1, fun i j ↦ hf.2 i.succ j⟩
    have earlier := ih tail (by omega) hs
    have hi := (prev.ready hs).receipt hreceipt
    have hp : RawPorts b (⟨fun i j ↦ dist (v i) (v j),
        some (fun i ↦ dist (x 0) (v i)), FairTape.embed w⟩ : Ports k T) := by
      refine ⟨hf.1, ?_, embed_bits w⟩
      intro q eq
      cases Option.some.inj eq
      exact hf.2 0
    have bill := tr.invocation hp hi hout (R := R)
      (by unfold historyWidth codeAllowance at hR; omega)
    have label := (bill.exit.counters.1 0).trans (Nat.add_le_add_left hout k)
    change PricedHistory _ _ _ _ _ _ _ _ _ ((t.ticks + 1) * tickPrice R)
    rw [arrival_price (show s.ticks + 1 ≤ t.ticks from tr.tick_mono)]
    exact .arrive hn earlier bill label (bill.exit.tick ht)

open RunningTime.RAM in
/-- Use the single size variable `k + b` only in the dominating polynomial.
The charged clock and the length of the fair tape still use `k` alone. -/
theorem history_budget (P : Program) (A d B e : ℕ) :
    ∃ C h : ℕ, ∀ k b : ℕ,
      let T := A * (k + 1) ^ d
      let L := B * (k + b + 1) ^ e
      T * tickPrice (historyWidth P k T L b) ≤ C * (k + b + 1) ^ h := by
  have z := Poly.input
  have size := z.add (Poly.const 1)
  have time := (Poly.const A).mul (size.pow d)
  have height := (Poly.const B).mul (size.pow e)
  have width := ((((Poly.const (codeAllowance P)).add z).add time).add height).add z
  obtain ⟨D, r, hd⟩ := tickPrice_poly
  obtain ⟨C, h, bound⟩ := time.mul ((Poly.const D).mul ((width.add (Poly.const 1)).pow r))
  refine ⟨C, h, fun k b ↦ ?_⟩
  dsimp only
  apply le_trans (Nat.mul_le_mul_left _ (hd _))
  apply le_trans _ (bound (k + b))
  dsimp only [historyWidth]
  gcongr <;> omega

/-- Uniform bit prices for actual finite-word executions. No rule, legality
or cost analysis for matching is required to attach the bill. -/
theorem PricedHistory.polynomial (P : Program) (A d B e : ℕ) :
    ∃ C h : ℕ, ∀ (X : Type) [MetricSpace X] (k b n : ℕ) (v : Fin k → X) (x : Fin n → X),
      let T := A * (k + 1) ^ d
      let L := B * (k + b + 1) ^ e
      let R := historyWidth P k T L b
      ∀ (w : Fin T → Fin 2) (s : State) (a : Fin n → ℕ),
        History L P v (FairTape.embed w) x s a → FitsInput b v x → n ≤ k → s.ticks ≤ T →
        PricedHistory L b R P v w x s a (s.ticks * tickPrice R) ∧
          s.ticks * tickPrice R ≤ C * (k + b + 1) ^ h := by
  obtain ⟨C, h, bound⟩ := history_budget P A d B e
  refine ⟨C, h, ?_⟩
  intro X _ k b n v x T L R w s a hist hf hn ht
  obtain ⟨priced, cost⟩ := of_history hist hf hn ht le_rfl
  exact ⟨priced, cost.trans (bound k b)⟩

end OnlineMetricMatching.PathAllocation.BitTrace
