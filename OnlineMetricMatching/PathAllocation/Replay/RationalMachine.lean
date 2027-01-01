module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace

/-!
# Rational execution of field instructions

The interpreter uses rational data throughout, including tests and tape clamping.
Only the comparison with the real machine uses casts. The loop counter is captured
at entry, and only the selected branch is evaluated. `replay` recovers every bounded
execution. Conversely, `run_trace` and `run_toReal` certify a successful rational run.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.RationalMachine

open RunningTime (Op Test Cmd)

/-- The machine state with an exact rational bank. -/
structure State where
  nat : ℕ → ℕ
  real : ℕ → ℚ
  ticks : ℕ
  draws : ℕ
  remaining : ℕ

/-- Read-only rational distances and tape coordinates. -/
structure Ports (k T : ℕ) where
  sites : Fin k → Fin k → ℚ
  current : Option (Fin k → ℚ)
  tape : Fin T → ℚ

variable {k T : ℕ}

/-- Charge one dispatch. -/
def State.tick (s : State) := { s with ticks := s.ticks + 1 }

/-- Write a natural register. -/
def State.putN (s : State) (d x : ℕ) := { s with nat := Function.update s.nat d x }

/-- Write a rational register. -/
def State.putR (s : State) (d : ℕ) (x : ℚ) := { s with real := Function.update s.real d x }

/-- Both comparisons include equality. -/
def holds (s : State) : Test → Prop
  | .natLE a b => s.nat a ≤ s.nat b
  | .realLE a b => s.real a ≤ s.real b

instance (s : State) (test : Test) : Decidable (holds s test) := by
  cases test <;> unfold holds <;> infer_instance

/-- Execute a primitive after dispatch. Transcendental instructions fail. -/
def apply (p : Ports k T) (s : State) : Op → Option State
  | .zero d => some (s.putN d 0)
  | .succ d a => some (s.putN d (s.nat a + 1))
  | .pred d a => some (s.putN d (s.nat a - 1))
  | .copyN d a => some (s.putN d (s.nat a))
  | .copyR d a => some (s.putR d (s.real a))
  | .cast d a => some (s.putR d (s.nat a))
  | .loadN d a => some (s.putN d (s.nat (s.nat a)))
  | .loadR d a => some (s.putR d (s.real (s.nat a)))
  | .storeN d a => some (s.putN (s.nat d) (s.nat a))
  | .storeR d a => some (s.putR (s.nat d) (s.real a))
  | .add d a b => some (s.putR d (s.real a + s.real b))
  | .sub d a b => some (s.putR d (s.real a - s.real b))
  | .mul d a b => some (s.putR d (s.real a * s.real b))
  | .div d a b =>
    if s.real b = 0 then none else some (s.putR d (s.real a / s.real b))
  | .log .. | .exp .. => none
  | .sites d a b =>
    if i : s.nat a < k then
      if j : s.nat b < k then some (s.putR d (p.sites ⟨_, i⟩ ⟨_, j⟩)) else none
    else none
  | .request d a => do
    let q ← p.current
    if i : s.nat a < k then
      if 0 < s.remaining then
        some { s.putR d (q ⟨_, i⟩) with remaining := s.remaining - 1 }
      else none
    else none
  | .draw d =>
    if i : s.draws < T then
      some { s.putR d (max 0 (min 1 (p.tape ⟨_, i⟩))) with draws := s.draws + 1 }
    else none

/-- Run the fixed number of iterations, charging one tick before each body. -/
def iterations (body : State → Option State) : ℕ → State → Option State
  | 0, s => some s
  | n + 1, s => (body s.tick).bind (iterations body n)

/-- Rational command execution, including every dispatch tick. -/
def run (p : Ports k T) : Cmd → State → Option State
  | .op o, s => apply p s.tick o
  | .seq a b, s => (run p a s.tick).bind (run p b)
  | .branch test a b, s => if holds s test then run p a s.tick else run p b s.tick
  | .loop i a, s => iterations (run p a) (s.nat i) s.tick

/-- Interpret the rational bank as a real bank, leaving the other fields intact. -/
noncomputable def State.toReal (s : State) : RunningTime.State :=
  ⟨s.nat, (fun x : ℚ ↦ (x : ℝ)) ∘ s.real, s.ticks, s.draws, s.remaining⟩

/-- Cast all inputs pointwise, retaining the presence or absence of the request. -/
noncomputable def Ports.toReal (p : Ports k T) : RunningTime.Ports k T :=
  ⟨fun i j ↦ p.sites i j, p.current.map fun q i ↦ (q i : ℝ), fun i ↦ p.tape i⟩

variable {p : Ports k T} {s r : State} {o : Op} {c : Cmd} {L n : ℕ}
  {t : RunningTime.State}

/-- Embedding preserves the complete natural bank, including the output cell. -/
@[simp] theorem State.toReal_nat (s : State) : s.toReal.nat = s.nat := rfl

/-- A read of the embedded bank returns the cast of the rational register. -/
@[simp] theorem State.toReal_real (s : State) (i : ℕ) :
    s.toReal.real i = (s.real i : ℝ) := rfl

/-- Dispatch commutes with the embedding. -/
@[simp] theorem State.toReal_tick (s : State) : s.tick.toReal = s.toReal.tick := rfl

/-- The real machine retains the exact state, including all hidden counters. -/
theorem State.toReal_injective : Function.Injective State.toReal := by
  rintro ⟨a, b, i, j, m⟩ ⟨c, d, u, v, w⟩ h
  simp only [toReal, RunningTime.State.mk.injEq] at h
  obtain ⟨rfl, hb, rfl, rfl, rfl⟩ := h
  have : b = d := funext fun x ↦ Rat.cast_injective (congrFun hb x)
  rw [this]

/-- The ports can also be distinguished after embedding, even without a request. -/
theorem Ports.toReal_injective : Function.Injective (Ports.toReal (k := k) (T := T)) := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [toReal, RunningTime.Ports.mk.injEq] at h
  obtain ⟨ha, hb, hc⟩ := h
  have hs : a = d := funext fun i ↦ funext fun j ↦ Rat.cast_injective (congrFun (congrFun ha i) j)
  have ht : c = f := funext fun i ↦ Rat.cast_injective (congrFun hc i)
  have hq : b = e := by
    cases b <;> cases e <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hb ⊢
    exact funext fun i ↦ Rat.cast_injective (congrFun hb i)
  rw [hs, ht, hq]

/-- Tests agree, including equal rational operands. -/
theorem holds_iff (s : State) (test : Test) : holds s test ↔ test.holds s.toReal := by
  cases test <;> simp [holds, RunningTime.Test.holds]

/-- On field instructions even failure agrees, including port and denominator checks. -/
theorem apply_toReal (p : Ports k T) (s : State) (ho : BitTrace.Field o) :
    (apply p s o).map State.toReal = o.apply p.toReal s.toReal := by
  cases o <;> simp only [BitTrace.Field] at ho
  case request =>
    cases h : p.current <;>
      simp only [apply, RunningTime.Op.apply, Ports.toReal, h, State.toReal, State.putR,
        Option.map_some, Option.map_none, Option.bind_eq_bind, Option.bind,
        RunningTime.State.putR, Function.comp_update, apply_dite (Option.map _),
        apply_ite (Option.map _)]
    rfl
  all_goals
    simp only [apply, RunningTime.Op.apply, State.toReal, Ports.toReal, State.putR,
      Option.map_some, Option.map_none, Function.comp_apply, Rat.cast_natCast,
      Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_eq_zero,
      Rat.cast_zero, Rat.cast_one,
      RunningTime.State.putR, Function.comp_update, apply_dite (Option.map _),
      apply_ite (Option.map _), Rat.cast_max, Rat.cast_min, State.putN,
      RunningTime.State.putN]
  all_goals rfl

/-- Replay one real field instruction at a rational input. -/
theorem replay_apply (ho : BitTrace.Field o) (h : o.apply p.toReal s.toReal = some t) :
    ∃ r, apply p s o = some r ∧ r.toReal = t :=
  Option.map_eq_some_iff.mp ((apply_toReal p s ho).trans h)

private theorem replay_aux {u : RunningTime.State}
    (h : BitTrace.Trace (BitTrace.Bounded L) p.toReal c u t) :
    ∀ s : State, s.toReal = u → ∃ r, run p c s = some r ∧ r.toReal = t := by
  induction h using BitTrace.Trace.rec
      (motive_2 := fun a m x y _ ↦ ∀ s : State, s.toReal = x →
        ∃ r, iterations (run p a) m s = some r ∧ r.toReal = y) with
  | op he hp =>
    rintro s rfl
    exact replay_apply (s := s.tick) hp.1 he
  | seq _ _ ia ib =>
    rintro s rfl
    obtain ⟨q, hq, eq⟩ := ia s.tick rfl
    rw [run, hq]
    exact ib q eq
  | yes ht _ ih =>
    rintro s rfl
    rw [run, ite_eq_left ((holds_iff s _).mpr ht)]
    exact ih s.tick rfl
  | no ht _ ih =>
    rintro s rfl
    rw [run, ite_eq_right (mt (holds_iff s _).mp ht)]
    exact ih s.tick rfl
  | loop _ ih =>
    rintro s rfl
    exact ih s.tick rfl
  | zero s hs => exact ⟨s, rfl, hs⟩
  | succ _ _ ia ib s hs =>
    obtain ⟨q, hq, eq⟩ := ia s.tick (congrArg RunningTime.State.tick hs)
    rw [iterations, hq]
    exact ib q eq

/-- Every bounded execution from rational inputs is reproduced exactly. Only executed
instructions must be field operations. The interpreter needs no height parameter. -/
theorem replay (h : BitTrace.Trace (BitTrace.Bounded L) p.toReal c s.toReal t) :
    ∃ r, run p c s = some r ∧ r.toReal = t :=
  replay_aux h s rfl

/-- Replay an iteration suffix with its original count, even if the body rewrites it. -/
theorem replay_iter (h : BitTrace.Iter (BitTrace.Bounded L) p.toReal c n s.toReal t) :
    ∃ r, iterations (run p c) n s = some r ∧ r.toReal = t := by
  induction n generalizing s with
  | zero => cases h; exact ⟨s, rfl, rfl⟩
  | succ n ih =>
    cases h with
    | succ ha hb =>
      obtain ⟨q, hq, rfl⟩ := replay (s := s.tick) ha
      rw [iterations, hq]
      exact ih hb

/-- A successful rational step cannot be a transcendental instruction. -/
theorem apply_field (h : apply p s o = some r) : BitTrace.Field o := by
  cases o <;> simp [BitTrace.Field, apply] at *

/-- Success of rational execution gives a real trace of field operations. -/
theorem run_trace (h : run p c s = some r) :
    BitTrace.Trace (fun o _ _ ↦ BitTrace.Field o) p.toReal c s.toReal r.toReal := by
  induction c generalizing s r with
  | op o =>
    rw [run] at h
    have ho := apply_field h
    exact .op (by rw [← State.toReal_tick, ← apply_toReal p s.tick ho, h]; rfl) ho
  | seq a b ia ib =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, hr⟩ := h
    exact .seq (ia hq) (ib hr)
  | branch test a b ia ib =>
    rw [run] at h
    split at h
    · exact .yes ((holds_iff s test).mp ‹_›) (ia h)
    · exact .no (mt (holds_iff s test).mpr ‹_›) (ib h)
  | loop i a ih =>
    rw [run] at h
    apply BitTrace.Trace.loop
    change BitTrace.Iter _ _ a (s.nat i) s.tick.toReal r.toReal
    generalize s.nat i = m at h ⊢
    generalize s.tick = u at h ⊢
    induction m generalizing u with
    | zero => cases Option.some.inj h; exact .zero
    | succ m im =>
      rw [iterations, Option.bind_eq_some_iff] at h
      obtain ⟨q, hq, hr⟩ := h
      exact .succ (ih hq) (im q hr)

/-- Successful rational execution agrees with the real interpreter on all registers
and counters. -/
theorem run_toReal (h : run p c s = some r) :
    c.run p.toReal s.toReal = some r.toReal :=
  (run_trace h).run

/-- Read either output bank directly from a successful replay, in particular the
copy label at natural register zero. -/
theorem output_registers (hr : run p c s = some r)
    (ht : c.run p.toReal s.toReal = some t) (i : ℕ) :
    r.nat i = t.nat i ∧ (r.real i : ℝ) = t.real i := by
  rw [← Option.some.inj ((run_toReal hr).symm.trans ht)]
  exact ⟨rfl, rfl⟩

end OnlineMetricMatching.PathAllocation.RationalMachine
