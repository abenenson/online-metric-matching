module

public import OnlineMetricMatching.PathAllocation.Replay.BitPricingLocal
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Pricing bounded executions

`Trace.priced` charges the exact tick difference, including the actual branch
and each iteration of the captured loop count. `tickPrice_poly` proves the
uniform per-tick tariff polynomial. The syntax and execution relation are
those of the real RAM. This is a cost convention for its rational runs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

variable {k N T L b R : ℕ} {p : Ports k N} {s t : State} {c : Cmd}

/-- A dense implementation reserves two banks of `m` cells, a site table,
one current row, a sequential tape prefix and loop counters. At most three
bank accesses need separate scans (the pointer can precede the data).
Charge 64 word passes per record at eight bit operations per bit of
a signed word of width `2*R+3`. These passes include both fields of
each rational, comparisons, copies, indexing, input and output. The 16 extra
records pay for dispatch, casts, signs, clock and branch/loop control.
The fixed program is hardwired with a control location per syntax node,
so a transition need not scan code or store a numerical program address.
Each loop captures one counter on entry and entry costs a tick.

Charge a padded rational instruction and reserve a separate schoolbook
reduction for an incoming fraction of height `b`. The tape stream supplies
one bit per draw on fair inputs. Input encoding and initialization of the
cursor and quota are obligations of the caller for a complete history. -/
def dispatchPrice (m k T b R : ℕ) : ℕ :=
  64 * (2 * m + k * k + k + 2 * T + 16) * (8 * (2 * R + 3)) +
    schoolbookCost (2 * R + 3) (2 * (b + 1)) + 4096 * (R + 1) ^ 3

/-- Uniform price with every capacity padded to the same parameter. -/
def tickPrice (R : ℕ) : ℕ := dispatchPrice R R R R R

open RunningTime.RAM in
theorem tickPrice_poly : RAM.Poly tickPrice := by
  have r := Poly.input
  have twice := (Poly.const 2).mul r
  have width := twice.add (Poly.const 3)
  have records := (((twice.add (r.mul r)).add r).add twice).add (Poly.const 16)
  have passes := ((Poly.const 64).mul records).mul ((Poly.const 8).mul width)
  have steps := (Poly.const 2).mul (r.add (Poly.const 1))
  have heavy := ((Poly.const 6).add steps).mul ((Poly.const 16).mul (width.pow 2))
  have light := ((Poly.const 16).add ((Poly.const 4).mul steps)).mul ((Poly.const 8).mul width)
  exact (passes.add (heavy.add light)).add ((Poly.const 4096).mul ((r.add (Poly.const 1)).pow 3))

theorem tickPrice_mono : Monotone tickPrice := by
  intro r R hr
  unfold tickPrice dispatchPrice schoolbookCost
  gcongr

/-- The denominator alone controls the step count in the input reduction.
The caller supplies both field widths when reading the fraction. -/
theorem inputCost_le {d : ℕ} (hd : d ≤ 2 ^ b) (n : ℤ) (R : ℕ) :
    schoolbookCost (2 * R + 3) (gcdCount d n.natAbs).2 ≤
      schoolbookCost (2 * R + 3) (2 * (b + 1)) := by
  have hpos : 0 < (2 : ℕ) ^ b := by positivity
  have h := gcdCount_snd_le (L := b + 1) (a := d) (by rw [pow_succ]; omega) n.natAbs
  unfold schoolbookCost
  gcongr

/-- A pre-dispatch certificate for the actual state and local syntax.
The register range can be embedded in the same two banks of size `R`
throughout an execution. -/
structure Frame (k T L b R : ℕ) (c : Cmd) (s : State) : Prop where
  room : 1 + maxReg c + k + T + L + b ≤ R
  clock : s.ticks < T
  invariant : NatBound k s
  natural : ∀ i, s.nat i ≤ k + T
  real : ∀ i, Encoded L (s.real i)
  budget : dispatchPrice (1 + maxReg c + k + T) k T b R ≤ tickPrice R

theorem frame (hn : NatBound k s) (hr : RealBound L s) (ht : s.ticks < T)
    (hR : 1 + maxReg c + k + T + L + b ≤ R) : Frame k T L b R c s := by
  refine ⟨hR, ht, hn, fun i ↦ (hn i).trans (Nat.add_le_add_left ht.le k),
    fun i ↦ encoded_of_fits (hr i), ?_⟩
  unfold tickPrice dispatchPrice schoolbookCost
  gcongr <;> omega

/-- All effective register indices fit in the padded banks. -/
theorem Frame.address {o : Op} (h : Frame k T L b R (.op o) s)
    {i : ℕ} (hi : i ∈ addresses o s) : i < R := by
  have hm := h.room
  have ha := addresses_lt o h.invariant h.clock.le hi
  omega

theorem Frame.test {e : Test} {a d : Cmd} (h : Frame k T L b R (.branch e a d) s)
    {i : ℕ} (hi : i ∈ testAddresses e) : i < R := by
  have := (testAddresses_bound e a d).2 i hi
  have := h.room
  omega

theorem Frame.loop {i : ℕ} {a : Cmd} (h : Frame k T L b R (.loop i a) s) : i < R := by
  have := loopAddress_bound i a
  have := h.room
  omega

/-- The same signed word accommodates natural values, literal and indirect
addresses, and either field of a register or an input fraction. -/
theorem Frame.width (h : Frame k T L b R c s) :
    R < 2 ^ (2 * R + 2) ∧ 2 ^ L < 2 ^ (2 * R + 2) ∧ 2 ^ b < 2 ^ (2 * R + 2) := by
  have := h.room
  refine ⟨Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.pow_lt_pow_right (by decide) (by omega), Nat.pow_lt_pow_right (by decide) (by omega)⟩

/-- Even simultaneous full scans, reduction of an input and arithmetic on
the observed pair fit the dispatch allowance. Unused work may be omitted. -/
theorem Frame.work_le {op : RationalOp} {x y : ℝ} (h : Frame k T L b R c s)
    (hw : PairWork L R op x y) {u v : ℚ} (hu : (u : ℝ) = x) (hv : (v : ℝ) = y)
    {d : ℕ} (hd : d ≤ 2 ^ b) (n : ℤ) :
    64 * (2 * (1 + maxReg c + k + T) + k * k + k + 2 * T + 16) * (8 * (2 * R + 3)) +
      schoolbookCost (2 * R + 3) (gcdCount d n.natAbs).2 + rationalCost R op u v ≤
        tickPrice R := by
  apply le_trans _ h.budget
  exact Nat.add_le_add (Nat.add_le_add_left (inputCost_le hd n R) _)
    (hw.2.2 u v hu hv).2.2.2

mutual
  /-- A dispatch-by-dispatch bill. Only the taken arm has a sub-bill.
  The indices are the command, actual endpoints and total bit charge. -/
  inductive Priced (k T L b R : ℕ) (p : Ports k N) :
      Cmd → State → State → ℕ → Prop where
    | op {o : Op} {s t : State} : o.apply p s.tick = some t → Bounded L o s t →
        Frame k T L b R (.op o) s → OpWork T L R p s o →
        Priced k T L b R p (.op o) s t (tickPrice R)
    | seq {a d s u t x y} : Frame k T L b R (.seq a d) s →
        Priced k T L b R p a s.tick u x → Priced k T L b R p d u t y →
        Priced k T L b R p (.seq a d) s t (tickPrice R + x + y)
    | yes {e a d s t x} : Frame k T L b R (.branch e a d) s →
        TestWork k T L R s e → e.holds s → Priced k T L b R p a s.tick t x →
        Priced k T L b R p (.branch e a d) s t (tickPrice R + x)
    | no {e a d s t x} : Frame k T L b R (.branch e a d) s →
        TestWork k T L R s e → ¬e.holds s → Priced k T L b R p d s.tick t x →
        Priced k T L b R p (.branch e a d) s t (tickPrice R + x)
    | loop {i a s t x} : Frame k T L b R (.loop i a) s →
        PricedIter k T L b R p a (s.nat i) s.tick t x →
        Priced k T L b R p (.loop i a) s t (tickPrice R + x)

  /-- Each nonempty suffix pays for its control tick and one body execution.
  The counter is the remaining part of the count captured on entry. -/
  inductive PricedIter (k T L b R : ℕ) (p : Ports k N) :
      Cmd → ℕ → State → State → ℕ → Prop where
    | zero {a s} : PricedIter k T L b R p a 0 s s 0
    | succ {a n s u t x y} : Frame k T L b R a s → n + 1 ≤ k + T →
        Priced k T L b R p a s.tick u x → PricedIter k T L b R p a n u t y →
        PricedIter k T L b R p a (n + 1) s t (tickPrice R + x + y)
end

private theorem single_bill (h : s.tick.ticks ≤ t.ticks) (w : ℕ) :
    (t.ticks - s.ticks) * w = w + (t.ticks - s.tick.ticks) * w := by
  have : s.tick.ticks = s.ticks + 1 := rfl
  rw [show t.ticks - s.ticks = 1 + (t.ticks - s.tick.ticks) by omega, add_mul, one_mul]

private theorem split_bill {u : State} (h : s.tick.ticks ≤ u.ticks) (g : u.ticks ≤ t.ticks)
    (w : ℕ) : (t.ticks - s.ticks) * w =
      w + (u.ticks - s.tick.ticks) * w + (t.ticks - u.ticks) * w := by
  rw [single_bill (h.trans g), show t.ticks - s.tick.ticks =
    (u.ticks - s.tick.ticks) + (t.ticks - u.ticks) by omega, add_mul, add_assoc]

private theorem tick_nat (h : NatBound k s) : NatBound k s.tick :=
  fun i ↦ (h i).trans (Nat.le_succ _)

/-- Any common padding suffices. Prices compose by adding actual tick
increments, without charging a skipped branch or an unexecuted body. -/
theorem Trace.priced (h : Trace (Bounded L) p c s t) (hn : NatBound k s)
    (hr : RealBound L s) (ht : t.ticks ≤ T) (hR : 1 + maxReg c + k + T + L + b ≤ R) :
    Priced k T L b R p c s t ((t.ticks - s.ticks) * tickPrice R) := by
  revert hn hr ht hR
  induction h using Trace.rec (motive_2 := fun a n u v _ ↦
      NatBound k u → RealBound L u → v.ticks ≤ T → 1 + maxReg a + k + T + L + b ≤ R →
      n ≤ k + T → PricedIter k T L b R p a n u v ((v.ticks - u.ticks) * tickPrice R)) with
  | @op o s t he hb =>
    intro hn hr ht hR
    have heq := (op_bounds he).1
    have hs : s.ticks < T := by omega
    rw [heq, Nat.add_sub_cancel_left, one_mul]
    exact .op he hb (frame hn hr hs hR) (opWork he hb hn hs.le (by omega))
  | seq ha hd ia id =>
    intro hn hr ht hR
    have hu := hd.tick_mono.trans ht
    have hs := ha.tick_mono.trans hu
    rw [split_bill ha.tick_mono hd.tick_mono]
    refine .seq (frame hn hr hs hR) (ia (tick_nat hn) hr hu ?_)
      (id (ha.nat_bound (tick_nat hn)).2 (ha.real_bound hr) ht ?_)
    all_goals rw [maxReg] at hR; omega
  | yes he ha ih =>
    intro hn hr ht hR
    have hs := ha.tick_mono.trans ht
    rw [single_bill ha.tick_mono]
    refine .yes (frame hn hr hs hR) (testWork _ hn hr (Nat.le_of_succ_le hs) (by omega))
      he (ih (tick_nat hn) hr ht ?_)
    rw [maxReg] at hR
    omega
  | no he hd ih =>
    intro hn hr ht hR
    have hs := hd.tick_mono.trans ht
    rw [single_bill hd.tick_mono]
    refine .no (frame hn hr hs hR) (testWork _ hn hr (Nat.le_of_succ_le hs) (by omega))
      he (ih (tick_nat hn) hr ht ?_)
    rw [maxReg] at hR
    omega
  | @loop i a s t hi ih =>
    intro hn hr ht hR
    have hs : s.ticks < T := hi.tick_mono.trans ht
    rw [single_bill hi.tick_mono]
    refine .loop (frame hn hr hs hR) (ih (tick_nat hn) hr ht ?_
      ((hn i).trans (Nat.add_le_add_left hs.le k)))
    rw [maxReg] at hR
    omega
  | zero =>
    rw [Nat.sub_self, zero_mul]
    exact .zero
  | succ ha hd ia id hn hr ht hR hc =>
    have hu := hd.tick_mono.trans ht
    have hs := ha.tick_mono.trans hu
    rw [split_bill ha.tick_mono hd.tick_mono]
    exact .succ (frame hn hr hs hR) hc (ia (tick_nat hn) hr hu hR)
      (id (ha.nat_bound (tick_nat hn)).2 (ha.real_bound hr) ht hR (by omega))

end OnlineMetricMatching.PathAllocation.BitTrace
