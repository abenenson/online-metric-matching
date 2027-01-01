module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysMemory

/-!
# Scalar commands on the logical banks

`N.spec` and `R.spec` return a value in temporary 96 without modifying
logical memory. `Guard.spec` reduces logical comparisons to RAM tests.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM RunningTime.Doubling

variable {s t : State} {a : Mem} {k T b i j : ℕ}

def pairN (i j : ℕ) := Cmd.seq (fetchN 96 31 (.direct i)) (fetchN 97 31 (.direct j))
def pairR (i j : ℕ) := Cmd.seq (fetchR 96 31 (.direct i)) (fetchR 97 31 (.direct j))
def pairTime (L b : ℕ) := 1 + access L b + access L b

theorem pairN_spec (p : Ports k T) (h : Rep s a t) (hi : i ≤ b) (hj : j ≤ b) :
    Exec p (pairN i j) t (pairTime (s.nat 31) b) (fun r ↦
      Rep s a r ∧ r.nat 96 = a.nat i ∧ r.nat 97 = a.nat j) := by
  refine Exec.seq (fetchN_spec p h.tick (i := .direct i) (d := 96) (base := 31) (b := b)
    (by decide) (by decide) le_rfl hi (fun _ f ↦ f.nat i)) ?_
  rintro u ⟨hu, left, _⟩
  exact (fetchN_spec p hu (i := .direct j) (d := 97) (base := 31) (b := b) (by decide) (by decide)
    le_rfl hj (fun _ f ↦ f.nat j)).post fun _ ⟨f, right, keep⟩ ↦
    ⟨f, (keep rfl).trans left, right⟩

theorem pairR_spec (p : Ports k T) (h : Rep s a t) (hi : i ≤ b) (hj : j ≤ b) :
    Exec p (pairR i j) t (pairTime (s.nat 31) b) (fun r ↦
      Rep s a r ∧ r.real 96 = a.real i ∧ r.real 97 = a.real j) := by
  refine Exec.seq (fetchR_spec p h.tick (i := .direct i) (d := 96) (base := 31) (b := b)
    (by decide) (by decide) le_rfl hi (fun _ f ↦ f.real i)) ?_
  rintro u ⟨hu, left, _⟩
  exact (fetchR_spec p hu (i := .direct j) (d := 97) (base := 31) (b := b) (by decide) (by decide)
    le_rfl hj (fun _ f ↦ f.real j)).post fun _ ⟨f, right, keep⟩ ↦
    ⟨f, (keep rfl).trans left, right⟩

def N.code : N → Cmd
  | .lit v => literal 96 v
  | .read src => fetchN 96 31 src
  | .succ i => .seq (fetchN 96 31 (.direct i)) (.op (.succ 96 96))
  | .pred i => .seq (fetchN 96 31 (.direct i)) (.op (.pred 96 96))
  | .size => .op (.copyN 96 2)
  | .copies => .op (.copyN 96 81)
  | .rows => .op (.copyN 96 82)
  | .request i => fetchN 96 85 (.indirect i)

def scalarTime (L b : ℕ) := 1 + pairTime L b + 1

private theorem copy_spec (p : Ports k T) (h : Rep s a t) (hi : 1 < i ∧ i < 96) :
    Exec p (.op (.copyN 96 i)) t (scalarTime (s.nat 31) b)
      (fun r ↦ Rep s a r ∧ r.nat 96 = s.nat i) := by
  refine Exec.weaken (Exec.op (t := t.tick.putN 96 (t.nat i)) rfl rfl
    ⟨h.tick.tempN (by decide) _, ?_⟩) ?_
  · simp [State.putN, h.reg i hi]
  unfold scalarTime
  omega

theorem N.spec (p : Ports k T) (h : Rep s a t) {e : N} (he : e.Valid (input s) b a) :
    Exec p e.code t (scalarTime (s.nat 31) b)
      (fun r ↦ Rep s a r ∧ r.nat 96 = e.eval (input s) a) := by
  have small : access (s.nat 31) b ≤ scalarTime (s.nat 31) b := by
    unfold scalarTime pairTime
    omega
  cases e with
  | lit v =>
    change v ≤ b at he
    unfold Exec
    rw [code, run_literal]
    refine ⟨_, rfl, ?_, (h.tempN (by decide) v).adv _, by simp [advance, State.putN, eval]⟩
    simp [advance, State.putN, scalarTime, pairTime, access, span]
    omega
  | read src =>
    exact (fetchN_spec p h (base := 31) (d := 96) (i := src) (b := b) (by decide) (by decide)
      le_rfl he (fun _ f ↦ f.nat _)).mono small fun _ g ↦ ⟨g.1, g.2.1⟩
  | size => exact copy_spec p h (i := 2) (by decide)
  | copies => exact copy_spec p h (i := 81) (by decide)
  | rows => exact copy_spec p h (i := 82) (by decide)
  | request i =>
    obtain ⟨l, u⟩ := h.layout.req
    change i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < s.nat 82 at he
    refine (fetchN_spec p h (base := 85) (d := 96) (i := .indirect i)
      (b := b) (by decide) (by decide) (by omega) ⟨he.1, he.2.1⟩
      (x := (input s).request (a.nat i)) ?_).mono small fun _ g ↦ ⟨g.1, g.2.1⟩
    exact fun _ f ↦ f.lowN (s.nat 85 + a.nat i) (by unfold Fixed; omega)
  | succ i | pred i =>
    change i ≤ b at he
    refine Exec.weaken (Exec.seq (fetchN_spec p h.tick (i := .direct i) (base := 31)
      (d := 96) (b := b) (by decide) (by decide) le_rfl he (fun _ f ↦ f.nat i))
      (B := 1) ?_) (by unfold scalarTime pairTime; omega)
    rintro r ⟨hr, val, _⟩
    simp only [Exec, Cmd.run, Op.apply, Option.some.injEq, exists_eq_left', eval]
    exact ⟨le_rfl, hr.tick.tempN (by decide) _, by simp [State.putN, State.tick, val]⟩

def FieldOp.code : FieldOp → Op
  | .add => .add 96 96 97
  | .sub => .sub 96 96 97
  | .mul => .mul 96 96 97
  | .div => .div 96 96 97

def R.code : R → Cmd
  | .read src => fetchR 96 31 src
  | .cast i => .seq (fetchN 96 31 (.direct i)) (.op (.cast 96 96))
  | .bin op i j => .seq (pairR i j) (.op op.code)
  | .metric i => fetchR 96 87 (.indirect i)
  | .cache i => fetchR 96 5 (.indirect i)

theorem R.spec (p : Ports k T) (h : Rep s a t) {e : R} (he : e.Valid (input s) b a) :
    Exec p e.code t (scalarTime (s.nat 31) b)
      (fun r ↦ Rep s a r ∧ r.real 96 = e.eval (input s) a) := by
  have small : access (s.nat 31) b ≤ scalarTime (s.nat 31) b := by
    unfold scalarTime pairTime
    omega
  cases e with
  | read src =>
    exact (fetchR_spec p h (base := 31) (d := 96) (i := src) (b := b) (by decide) (by decide)
      le_rfl he (fun _ f ↦ f.real _)).mono small fun _ g ↦ ⟨g.1, g.2.1⟩
  | metric i =>
    obtain ⟨l, u⟩ := h.layout.table
    change i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < s.nat 81 * s.nat 81 at he
    refine (fetchR_spec p h (base := 87) (d := 96) (i := .indirect i)
      (b := b) (by decide) (by decide) (by omega) ⟨he.1, he.2.1⟩
      (x := (input s).metric (a.nat i)) ?_).mono small fun _ g ↦ ⟨g.1, g.2.1⟩
    exact fun _ f ↦ f.lowR (s.nat 87 + a.nat i) (by unfold Fixed; omega)
  | cache i =>
    obtain ⟨l, u⟩ := h.layout.cache
    change i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < (s.nat 2 + 1) ^ 29 at he
    refine (fetchR_spec p h (base := 5) (d := 96) (i := .indirect i)
      (b := b) (by decide) (by decide) (by omega) ⟨he.1, he.2.1⟩
      (x := (input s).cache (a.nat i)) ?_).mono small fun _ g ↦ ⟨g.1, g.2.1⟩
    exact fun _ f ↦ f.lowR (s.nat 5 + a.nat i) (by unfold Fixed; omega)
  | cast i =>
    change i ≤ b at he
    refine Exec.weaken (Exec.seq (fetchN_spec p h.tick (i := .direct i) (base := 31)
      (d := 96) (b := b) (by decide) (by decide) le_rfl he (fun _ f ↦ f.nat i))
      (B := 1) ?_) (by unfold scalarTime pairTime; omega)
    rintro r ⟨hr, val, _⟩
    exact Exec.op (t := r.tick.putR 96 (r.nat 96)) rfl rfl
      ⟨hr.tick.tempR (by decide) _, by simp [State.putR, val, eval]⟩
  | bin op i j =>
    rw [Valid] at he
    refine Exec.seq (pairR_spec p h.tick he.1 he.2.1) ?_
    rintro r ⟨hr, x, y⟩
    refine Exec.op (t := r.tick.putR 96 (op.eval (a.real i) (a.real j))) ?_ rfl
      ⟨hr.tick.tempR (by decide) _, by simp [State.putR, eval]⟩
    cases op <;> simp [FieldOp.code, FieldOp.eval, Op.apply, State.tick, x, y]
    exact he.2.2 rfl

def Guard.code : Guard → Cmd
  | .natLE i j => pairN i j
  | .realLE i j => pairR i j

def Guard.test : Guard → Test
  | .natLE .. => .natLE 96 97
  | .realLE .. => .realLE 96 97

theorem Guard.spec (p : Ports k T) (h : Rep s a t) {g : Guard} (hg : g.Valid b) :
    Exec p g.code t (pairTime (s.nat 31) b) (fun r ↦
      Rep s a r ∧ (g.test.holds r ↔ g.holds a)) := by
  cases g with
  | natLE i j =>
    rw [Valid] at hg
    exact (pairN_spec p h hg.1 hg.2).post fun _ ⟨f, x, y⟩ ↦
      ⟨f, by simp [test, Test.holds, holds, x, y]⟩
  | realLE i j =>
    rw [Valid] at hg
    exact (pairR_spec p h hg.1 hg.2).post fun _ ⟨f, x, y⟩ ↦
      ⟨f, by simp [test, Test.holds, holds, x, y]⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
