module

public import OnlineMetricMatching.DistanceReduction.DyadicPhases
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FieldSimp

/-!
# Components at a fixed phase budget

Reachability uses the true metric. Inside a component, raise all positive
distances to at least the budget divided by the global server count. The local simulation runs
a separate matching rule on each modified component.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function
open scoped Classical
variable {X S : Type} [MetricSpace X] {n k : ℕ} {B : ℝ}

/-- The graph of pairs affordable at budget B. -/
def graph (X : Type) [MetricSpace X] (B : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ dist x y ≤ B
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem walk_dist {x y : X} (p : (graph X B).Walk x y) :
    dist x y ≤ p.length * B := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (dist_triangle _ v _).trans (add_le_add e.2 ih)

theorem component_diameter [Fintype X] {x y : X} (hb : 0 ≤ B)
    (h : (graph X B).connectedComponentMk x = (graph X B).connectedComponentMk y) :
    dist x y ≤ (Fintype.card X - 1 : ℝ) * B := by
  apply (SimpleGraph.ConnectedComponent.exact h).elim_path
  intro p
  apply (walk_dist p.val).trans
  apply mul_le_mul_of_nonneg_right _ hb
  have ht : (p.val.length : ℝ) + 1 ≤ Fintype.card X := by
    exact_mod_cast p.property.length_lt
  linarith

/-- A copy of a component with its own metric. -/
structure Cell (c : (graph X B).ConnectedComponent) (k : ℕ) where
  point : X
  inside : (graph X B).connectedComponentMk point = c

variable {c : (graph X B).ConnectedComponent}

theorem Cell.ext_point {x y : Cell c k} (h : x.point = y.point) : x = y := by
  cases x; cases y; congr

instance [Finite X] : Finite (Cell c k) :=
  Finite.of_injective Cell.point fun _ _ ↦ Cell.ext_point

/-- Flooring off the diagonal. -/
def raised (x y : Cell c k) : ℝ :=
  if x = y then 0 else max (dist x.point y.point) (B / k)

theorem le_raised (x y : Cell c k) : dist x.point y.point ≤ raised x y := by
  unfold raised
  split
  · subst y; simp
  · exact le_max_left _ _

instance : MetricSpace (Cell c k) where
  dist := raised
  dist_self x := by simp [raised]
  dist_comm x y := by simp [raised, eq_comm, dist_comm]
  dist_triangle x y z := by
    have hxy := dist_nonneg.trans (le_raised x y)
    have hyz := dist_nonneg.trans (le_raised y z)
    unfold raised at *
    by_cases h : x = z
    · rw [ite_eq_left h]; exact add_nonneg hxy hyz
    rw [ite_eq_right h]
    refine max_le ((dist_triangle _ y.point _).trans
      (add_le_add (le_raised x y) (le_raised y z))) ?_
    by_cases he : x = y
    · subst y
      rw [ite_eq_right h]
      exact le_add_of_nonneg_of_le hxy (le_max_right _ _)
    rw [ite_eq_right he]
    exact le_add_of_le_of_nonneg (le_max_right _ _) hyz
  eq_of_dist_eq_zero := by
    intro x y h
    exact Cell.ext_point (dist_eq_zero.mp (le_antisymm ((le_raised x y).trans_eq h) dist_nonneg))

theorem aspect [Fintype X] (hk : Fintype.card X ≤ k) (hb : 0 < B)
    (x y : Cell c k) (hne : x ≠ y) :
    B / k ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2 * (B / k) := by
  have hu := component_diameter hb.le (x.inside.trans y.inside.symm)
  have h1 : (1 : ℝ) ≤ Fintype.card X := by
    have : Nonempty X := ⟨x.point⟩
    exact_mod_cast Fintype.card_pos (α := X)
  have h2 : (Fintype.card X : ℝ) ≤ k := by exact_mod_cast hk
  have h3 := h1.trans h2
  have h4 : (k : ℝ) ≠ 0 := by linarith
  change _ ≤ raised x y ∧ raised x y ≤ _
  rw [raised, ite_eq_right hne, show (k : ℝ)^2 * (B / k) = k * B by field_simp]
  exact ⟨le_max_right _ _, max_le (hu.trans (mul_le_mul_of_nonneg_right (by linarith) hb.le))
    ((div_le_self hb.le h3).trans (le_mul_of_one_le_left hb.le h3))⟩

theorem raised_le (hb : 0 ≤ B) (x y : Cell c k) :
    dist x y ≤ dist x.point y.point + B / k := by
  change raised x y ≤ _
  unfold raised
  split
  · exact add_nonneg dist_nonneg (by positivity)
  · exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left dist_nonneg)

/-- Every optimum edge stays inside its request's component. -/
theorem within_component {v : S → X} {x : Fin n → X} {a : Fin n → S}
    (h : cost v x a ≤ B) (i : Fin n) :
    (graph X B).connectedComponentMk (x i) =
      (graph X B).connectedComponentMk (v (a i)) := by
  by_cases he : x i = v (a i)
  · rw [he]
  apply SimpleGraph.ConnectedComponent.sound
  apply SimpleGraph.Adj.reachable
  exact ⟨he, (single_le_sum (f := fun r ↦ dist (x r) (v (a r)))
    (fun _ _ ↦ dist_nonneg) (mem_univ i)).trans h⟩

end OnlineMetricMatching
