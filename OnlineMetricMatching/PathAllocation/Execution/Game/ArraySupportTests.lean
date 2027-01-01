module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportSlots
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudgetScales

/-!
# Tests and bounded counts for support queries

`count_spec` counts a finite set using a bit at each occupied address. The
summand need only be readable at keys, even when the layout has holes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySupport

open LocalArrays RunningTime.RAM
open LocalArrays.Expr (lit ifLE idx)
open ArraySites (Reads)
open ArrayCells (branch)
open scoped Classical

/-- Space for the occupied rectangle and the sampled scale expressions. -/
def budget (k : ℕ) := ArrayCells.budget k + Expr.budgetBound k

/-- All scans use bounds polynomial in the copy count. -/
theorem budget_poly : Poly budget := by
  have next := Poly.input.add (.const 1)
  have ten := (Poly.const 10).add .input
  have scale : Poly Expr.scaleBudget :=
    .add (.mul (.const 52) next) (.mul (.const 2) (.pow 2 .input))
  exact .add ArrayCells.budget_poly
    (.add (.add (.add (.add (.add (.const 512) scale) ten) (.pow 3 ten))
      (.mul (.const 16) (.pow 12 next))) (.const 2))

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {i j : Expr Γ ℕ} {p q : Prop} [Decidable p] [Decidable q] {m n : ℕ}

theorem cells_le (hb : budget u.k ≤ b) : ArrayCells.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans hb

theorem scales_le (hb : budget u.k ≤ b) : Expr.budgetBound u.k ≤ b :=
  (Nat.le_add_left ..).trans hb

theorem zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩

theorem one (hb : budget u.k ≤ b) : Reads u a z s b (lit 1) 1 :=
  ⟨(by decide : 1 ≤ 512).trans (Expr.budget_const (scales_le hb)), rfl⟩

/-- Conjunction of two bits. -/
def both (i j : Expr Γ ℕ) := ifLE i (lit 0) (lit 0) j

theorem both_spec (hi : Reads u a z s b i (if p then 1 else 0))
    (hj : Reads u a z s b j (if q then 1 else 0)) :
    Reads u a z s b (both i j) (if p ∧ q then 1 else 0) := by
  by_cases h : p <;> simpa [both, h] using branch hi zero zero hj

/-- Disjunction of two bits. -/
def either (i j : Expr Γ ℕ) := ifLE i (lit 0) j (lit 1)

theorem either_spec (hb : budget u.k ≤ b) (hi : Reads u a z s b i (if p then 1 else 0))
    (hj : Reads u a z s b j (if q then 1 else 0)) :
    Reads u a z s b (either i j) (if p ∨ q then 1 else 0) := by
  by_cases h : p <;> simpa [either, h] using branch hi zero hj (one hb)

/-- Negation of a bit. -/
def invert (i : Expr Γ ℕ) := i.indicator (lit 0)

theorem invert_spec (hb : budget u.k ≤ b) (hi : Reads u a z s b i (if p then 1 else 0)) :
    Reads u a z s b (invert i) (if ¬p then 1 else 0) := by
  by_cases h : p <;> simpa [invert, Expr.indicator, h] using branch hi zero (one hb) zero

/-- Equality of two natural keys. -/
def same (i j : Expr Γ ℕ) := ifLE i j (j.indicator i) (lit 0)

theorem same_spec (hb : budget u.k ≤ b) (hi : Reads u a z s b i m)
    (hj : Reads u a z s b j n) : Reads u a z s b (same i j) (if m = n then 1 else 0) := by
  simpa only [same, Expr.indicator, ← ite_and, ← le_antisymm_iff] using
    branch hi hj (branch hj hi (one hb) zero) zero

/-- Strict comparison without incrementing either input. -/
def strict (i j : Expr Γ ℕ) := ifLE j i (lit 0) (lit 1)

theorem strict_spec (hb : budget u.k ≤ b) (hi : Reads u a z s b i m)
    (hj : Reads u a z s b j n) : Reads u a z s b (strict i j) (if m < n then 1 else 0) := by
  simpa only [strict, ← not_le, ite_not] using branch hj hi zero (one hb)

/-- Count a set by testing its members in a padded array. -/
theorem count_spec {A : Type} [Fintype A] [DecidableEq A] (S : Slots A) (L : Finset A)
    {C : SlotCode Γ.indexed} {term : Expr Γ.indexed ℕ}
    (hb : budget u.k ≤ b) (len : Reads u a z s b i S.size)
    (spec : ∀ j : ℕ, C.Spec S u a (z, j) s b)
    (body : ∀ x, Reads u a (z, S.key x) s b term (if x ∈ L then 1 else 0)) :
    Reads u a z s b (Expr.sumNSlots i (C.active idx) term) L.card := by
  have key (j : ℕ) : Reads u a (Γ := Γ.indexed) (z, j) s b idx j := ⟨trivial, rfl⟩
  have hit := fun j hj ↦ (spec j).active_iff (key j) hj
  constructor
  · refine Expr.sumNSlots_ok S len.ok len.eval (spec 0).bound
      (fun j hj ↦ ((spec j).active (key j) hj).ok) hit fun x ↦ ⟨(body x).ok, ?_⟩
    rw [(body x).eval]
    split
    · exact (by decide : 1 ≤ 512).trans (Expr.budget_const (scales_le hb))
    · exact Nat.zero_le _
  · rw [Expr.sumNSlots_eval S (fun x ↦ if x ∈ L then 1 else 0) len.eval hit
      (fun x ↦ (body x).eval), ← Finset.sum_filter]
    simp

end OnlineMetricMatching.PathAllocation.ArraySupport
