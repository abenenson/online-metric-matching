module

public import OnlineMetricMatching.Model

/-!
# Projection to the support of the supply

The fixed choice of a nearest copy is a function of the request point alone. The distance
reduction uses the two projection inequalities to return to arbitrary requests.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

variable {X S Y : Type} [Fintype S] {n : ℕ}

/-- Apply a fixed map to every observed request. -/
def Rule.pull (p : Rule Y S) (f : X → Y) : Rule X S where
  run x h := p.run (f ∘ x) h
  legal x h := p.legal _ h
  past x y h := by
    rw [push, Fin.comp_cons]
    exact p.past _ _ h

/-- Keep the same lottery when changing the request alphabet. -/
def Lottery.map {α β : Type} (p : Lottery α) (f : α → β) : Lottery β :=
  ⟨p.Coin, p.prob, p.nonneg, p.total, f ∘ p.draw⟩

variable [MetricSpace X] [Nonempty S] (v : S → X)

/-- Projection into the subspace of occupied points. -/
def project (y : X) : Set.range v :=
  let i := (univ.exists_min_image (fun i ↦ dist y (v i)) univ_nonempty).choose
  ⟨v i, i, rfl⟩

theorem project_le (y : X) (i : S) : dist y (project v y).val ≤ dist y (v i) :=
  (univ.exists_min_image (fun i ↦ dist y (v i)) univ_nonempty).choose_spec.2 i (mem_univ i)

/-- Total movement to the occupied subspace. -/
def movement (x : Fin n → X) := ∑ r, dist (x r) (project v (x r)).val

theorem movement_le (x : Fin n → X) (h : n ≤ Fintype.card S) :
    movement v x ≤ opt v x := by
  obtain ⟨a, _, he, _⟩ := exists_optimal v x h
  rw [← he]
  exact sum_le_sum fun r _ ↦ project_le v _ (a r)

/-- Original server labels in the smaller space. -/
def sites (i : S) : Set.range v := ⟨v i, i, rfl⟩

theorem projected_opt (x : Fin n → X) (h : n ≤ Fintype.card S) :
    opt (sites v) (project v ∘ x) ≤ 2 * opt v x := by
  obtain ⟨a, ha, he, _⟩ := exists_optimal v x h
  refine (opt_le ha).trans ?_
  rw [two_mul, ← he, cost, cost, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change dist (project v (x i)).val (v (a i)) ≤ _
  exact (dist_triangle_left _ _ (x i)).trans
    (add_le_add (project_le v _ _) le_rfl)

/-- A projected ratio R gives ratio 1 + 2R on the original metric. -/
theorem project_reduction (p : Algorithm (Set.range v) S) {R : ℝ} (hR : 0 ≤ R)
    (hp : Competitive (sites v) p R) :
    Competitive v (p.map fun r ↦ r.pull (project v)) (1 + 2 * R) := by
  intro n x h
  calc
    _ ≤ movement v x + expected (sites v) p (project v ∘ x) h := by
      unfold expected Lottery.mean
      rw [← one_mul (movement v x), ← p.total, sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      change p.prob i * cost v x _ ≤ _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      unfold movement cost
      rw [← sum_add_distrib]
      exact sum_le_sum fun r _ ↦ dist_triangle (x r) (project v (x r)).val _
    _ ≤ opt v x + R * (2 * opt v x) := add_le_add (movement_le v x h)
      ((hp _ h).trans (mul_le_mul_of_nonneg_left (projected_opt v x h) hR))
    _ = _ := by ring

end OnlineMetricMatching
