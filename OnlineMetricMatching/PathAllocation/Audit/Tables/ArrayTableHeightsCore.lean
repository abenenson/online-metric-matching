module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeHeight
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayFill
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LocalScalarBounds

/-!
# Table heights and regular local statements

`Heights.tables` checks writes to odd addresses in the real bank. Starting
with a bounded table, these checks preserve the same bound at every loop
iteration. `Regular` lifts it to a polynomial bound on all real writes,
without a height assumption on the initial even cells.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

/-- Test the effective address, including the case of an indirect write. -/
def Heights.tables (L : ℕ) : ScalarChecks where
  nat _ _ _ _ := True
  real u m d e := Odd (d.get m) → Fits L (e.eval u m)
  branch _ _ _ := True
  loop _ _ _ := True

/-- The statement has one polynomial for all safe runs with bounded sources
and table writes. The polynomial can depend on the fixed program text. -/
def Regular (c : Stmt) : Prop :=
  ∃ p, Poly p ∧ ∀ {u a L}, 1 ≤ L → c.Safe u L a → Heights.Original L 0 a →
    c.checks (Heights.sources L) u a → c.checks (Heights.tables L) u a →
    c.checks (Heights.writes (p L)) u a

namespace Heights

variable {c : Stmt} {u : Input} {a : Mem} {L K : ℕ}

/-- The source checks used by the expression rules and the natural bounds agree. -/
theorem sources_eq (L : ℕ) : sources L = ScalarChecks.sources L := by
  unfold sources ScalarChecks.sources
  congr 1
  funext u m d e
  cases e <;> rfl

theorem writes_eq (L : ℕ) : writes L = ScalarChecks.writes L := rfl

theorem tables_mono (h : c.checks (tables L) u a) (le : L ≤ K) :
    c.checks (tables K) u a :=
  weaken (by intros; trivial) (fun _ _ _ f odd ↦ (f odd).mono le)
    (by intros; trivial) (by intros; trivial) h

/-- The table invariant is stable along any prefix of an executed loop. -/
theorem table_prefix {i : ℕ} (ha : Original L 0 a)
    (step : ∀ j < i, Original L 0 ((c.run u)^[j] a) →
      Original L 0 (c.run u ((c.run u)^[j] a))) :
    ∀ j ≤ i, Original L 0 ((c.run u)^[j] a) := by
  intro j hj
  induction j with
  | zero => exact ha
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact step j hj (ih (by omega))

/-- The check on executed writes preserves the initial odd-cell bound.
The even cells may be arbitrarily large, both before and after the run. -/
theorem Original.run (ha : Original L 0 a) (h : c.checks (tables L) u a) :
    Original L 0 (c.run u a) := by
  induction c generalizing a with
  | setN => rw [Stmt.run]; exact ⟨ha.table⟩
  | setR d e =>
    rw [Stmt.checks] at h
    rw [Stmt.run]
    constructor
    intro i
    simp only [Mem.putR, Function.update_apply]
    split
    · rename_i eq
      exact h ⟨i, eq.symm⟩
    exact ha.table i
  | seq c d ih jh =>
    rw [Stmt.checks] at h
    rw [Stmt.run]
    exact jh (ih ha h.1) h.2
  | branch g c d ih jh =>
    rw [Stmt.checks] at h
    rw [Stmt.run]
    split
    · exact ih ha (h.2.1 ‹_›)
    exact jh ha (h.2.2 ‹_›)
  | loop i c ih =>
    rw [Stmt.checks] at h
    rw [Stmt.run]
    exact table_prefix (c := c) (u := u) (i := a.nat i) ha
      (fun j hj init ↦ ih init (h.2 j hj)) _ le_rfl

end Heights

end OnlineMetricMatching.PathAllocation.LocalArrays
