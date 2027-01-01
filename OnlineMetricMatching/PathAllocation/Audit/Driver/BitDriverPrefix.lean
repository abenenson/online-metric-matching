module

public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitDriverSpec

/-!
# One grid along the actual execution

`prefix_invariant` retains the trace, the grid invariant and the replay data after each
prefix. The final tick count bounds all earlier invocations, independently of
the upper bound in the response specification.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitDriver

open RunningTime RunningTime.Doubling RunningTime.RAM BitTrace

variable {k n T q L W b : ℕ} {Y : Type} [MetricSpace Y] {v : Fin k → Y}
  {hk : 1 ≤ k} {w : Fin T → Fin 2} {x : Fin n → Y}

private theorem literal_plain (d n : ℕ) : AllOps BitAudit.Plain (literal d n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

private theorem power_plain (d n : ℕ) : AllOps BitAudit.Plain (power d n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- Setup uses integer loops for address arithmetic and only reads or copies reals. -/
theorem setup_plain (d a : ℕ) : AllOps BitAudit.Plain (setup d a) := by
  simp [setup, prepare, boot, saveDraw, allocate, startSlots, assign, RAM.mul, incBy,
    counters, collect, putRow, putSite, endRow, AllOps, literal_plain, power_plain, BitAudit.Plain]

private theorem draw_grid (h : InputGrid q L v hk x) (i : Fin T) :
    OnGrid q L (max 0 (min 1 (FairTape.embed w i))) := by
  unfold FairTape.embed
  generalize w i = j
  fin_cases j
  · simpa using h.zero
  · simpa using h.one

private theorem source_grid (h : InputGrid q L v hk x) (hw : L + k + T + 1 ≤ W) :
    BitGrid.Grid (source v (FairTape.embed w)) q L T W :=
  ⟨h.pos, h.le, hw, h.metric, (fun _ he ↦ by cases he), draw_grid h⟩

private theorem request_grid {z : Fin (n + 1) → Y} (h : InputGrid q L v hk z)
    (hw : L + k + T + 1 ≤ W) :
    BitGrid.Grid (request v (FairTape.embed w) (z 0)) q L T W := by
  refine ⟨h.pos, h.le, hw, h.metric, ?_, draw_grid h⟩
  intro f he
  cases Option.some.inj he
  exact h.request 0

private theorem phase_grid {z : Fin (n + 1) → Y} (h : InputGrid q L v hk z) :
    PhaseGrid q L (sites v)
      (Doubling.budget (sites v) (nearest v hk ∘ push (z 0) (Fin.tail z))) := by
  rw [show push (z 0) (Fin.tail z) = z from Fin.cons_self_tail z]
  exact ⟨h.current.budget, h.current.divK, h.current.scale, h.current.scaled⟩

/-- A prefix keeps its exact answer history, fixed-grid memory and the ordinary
replay invariant. The denominator and widths are fixed throughout the induction. -/
theorem prefix_invariant [Finite Y] {policy : Cmd} {clock height : ℕ → ℕ}
    (step : Step policy clock height) (ht : (k + 1)^29 ≤ T)
    (hw : inputBits (k + b) + k + T + 1 ≤ height (k + b + T))
    (f : Doubling.Family (sites v)) (hf : ∀ y : Y,
      PolicySpec (request v (FairTape.embed w) y) policy f 29 40 (clock k))
    (hn : n ≤ Fintype.card (Fin k)) (grid : InputGrid q (inputBits (k + b)) v hk x)
    {s : State} {a : Fin n → ℕ}
    (run : (driver 29 40 (respondCmd policy)).run v (FairTape.embed w) x = some (s, a))
    (cap : s.ticks ≤ T) :
    History (height (k + b + T)) (driver 29 40 (respondCmd policy)) v (FairTape.embed w) x s a ∧
    BitGrid.I k q (inputBits (k + b)) s ∧ Persistent v hk f 29 40 (FairTape.embed w) x hn s := by
  induction n generalizing s with
  | zero =>
    simp only [Program.run, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at run
    obtain ⟨r, hr, he, ha⟩ := run
    subst s a
    have g := source_grid (w := w) grid hw
    have audit : g.spec.Audit (setup 29 40) (initial k) :=
      BitAudit.Spec.Audit.of_plain (setup_plain _ _)
    obtain ⟨tr, inv⟩ := audit r hr cap (BitGrid.initial _ _ _)
    obtain ⟨t, he, _, hi⟩ := setup_spec (source v (FairTape.embed w)) 29 40 ht
    have eq : t = r := Option.some.inj (he.symm.trans hr)
    subst t
    exact ⟨.setup tr, inv, Persistent.init hk f (fun _ _ ↦ rfl) hi x⟩
  | succ n ih =>
    simp only [Program.run, Program.arrive, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨r, ans⟩, old, t, ⟨u, hu, he⟩, hs, ha⟩ := run
    subst s a t
    let p := request v (FairTape.embed w) (x 0)
    have exec : (respondCmd policy).run p { r.tick with remaining := k } = some u := hu
    have endCap : u.ticks ≤ T := (Nat.le_succ _).trans cap
    have oldCap : r.ticks ≤ T :=
      (Nat.le_succ _).trans ((Trace.trivial exec).tick_mono.trans endCap)
    obtain ⟨tr, inv, pers⟩ := ih (Nat.le_of_succ_le hn) grid.tail old oldCap
    have g := request_grid (w := w) grid hw
    have audit := step Y k T v hk ht w f b n (Fin.tail x) (x 0) hn (hf _) q g
      (phase_grid grid) r pers
    obtain ⟨checked, nextInv⟩ := audit u exec endCap (BitGrid.receipt inv)
    obtain ⟨t, he, _, nextPers, _⟩ := respond_spec k T policy (clock k) v hk f p (x 0)
      (fun _ _ ↦ rfl) rfl (hf _) (Fin.tail x) hn _ pers.receive rfl
    have eq : t = u := Option.some.inj (he.symm.trans exec)
    subst t
    rw [show push (x 0) (Fin.tail x) = x from Fin.cons_self_tail x] at nextPers
    exact ⟨.arrive tr checked, BitGrid.tick nextInv, nextPers.tick⟩

end OnlineMetricMatching.PathAllocation.BitDriver
