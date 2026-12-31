module

public import OnlineMetricMatching.TreeRule.RecursiveCost

/-!
# Summation by split level

An internal node at split j is a cell at height j+1. The children at height j
partition it, even when the same subset occurs at both heights. The charging argument chooses a
reference injection for each such node.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree.Hierarchy
open Finset Function
open scoped Classical
variable {X S : Type} [Fintype X] (H : Hierarchy X) {j l : ℕ} {u : Finset X}

theorem nested (hj : j ≤ H.J + 1) (hl : l ≤ j) (x : X) : H.cell l x ⊆ H.cell j x := by
  induction j, hl using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact (ih (by omega)).trans (H.refine j (by omega) x)

theorem below_node (hu : H.Node j u) (hn : u.Nonempty) : H.below j u = {u} := by
  obtain ⟨x, hx⟩ := hn
  ext w
  rw [below, mem_image, mem_singleton]
  exact ⟨fun ⟨y, hy, he⟩ ↦ he.symm.trans (H.cell_eq hu hy),
    fun he ↦ ⟨x, hx, (H.cell_eq hu hx).trans he.symm⟩⟩

theorem below_union (hj : j ≤ H.J) (hu : H.Node (j + 1) u) (l : ℕ) :
    H.below l u = (H.below j u).biUnion (H.below l) := by
  ext a
  simp only [below, mem_image, mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, x, H.mem j x, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨y, (H.cell_eq hu hx) ▸ H.refine j hj x hy, rfl⟩

theorem below_disjoint (hj : j ≤ H.J) (hl : l ≤ j) (u : Finset X) :
    (↑(H.below j u) : Set (Finset X)).PairwiseDisjoint (H.below l) := by
  intro a ha b hb hn
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  obtain ⟨t, ht, he⟩ := mem_image.mp hc'
  have hzt : z ∈ H.cell j t := H.nested (by omega) hl t (he.symm ▸ H.mem l z)
  exact hn ((H.same _ _ _ hz).symm.trans ((H.same _ _ _ hzt).trans (H.same _ _ _ ht)))

theorem nodeSum_levels (f : ℕ → Finset X → ℝ) (hj : j ≤ H.J + 1) (hu : H.Node j u) :
    H.nodeSum f j u = ∑ l ∈ range j, ∑ w ∈ H.below (l + 1) u, f l w := by
  induction j generalizing u with
  | zero => simp [nodeSum]
  | succ j ih =>
    have hn : u.Nonempty := by obtain ⟨x, rfl⟩ := hu; exact ⟨x, H.mem _ _⟩
    rw [nodeSum, sum_range_succ_comm, H.below_node hu hn, sum_singleton]
    congr 1
    rw [sum_coe_sort (H.below j u) (H.nodeSum f j)]
    calc
      _ = ∑ a ∈ H.below j u, ∑ l ∈ range j, ∑ w ∈ H.below (l + 1) a, f l w := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨x, _, he⟩ := mem_image.mp ha
        exact ih (by omega) ⟨x, he⟩
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro l hl
        rw [H.below_union (by omega : j ≤ H.J) hu (l + 1),
          sum_biUnion (H.below_disjoint (by omega) (mem_range.mp hl) u)]

/-- The weighted excess bill, indexed by split and then by cell. -/
theorem bill_levels [Fintype S] (v : S → X) {n : ℕ} (x : Fin n → X) :
    H.bill v x (H.J + 1) univ =
      ∑ j ∈ range (H.J + 1), ∑ u ∈ H.below (j + 1) univ,
        2 ^ j * H.weight j u * H.excess v x j u := by
  rcases isEmpty_or_nonempty X with he|hn
  · have ht : IsEmpty ↥(H.below H.J univ) :=
        ⟨fun i ↦ by have := i.property; simp [below] at this⟩
    rw [bill, nodeSum, excess, Split.excess]
    conv_lhs => simp
    simp [below]
  · obtain ⟨y⟩ := hn
    exact H.nodeSum_levels _ le_rfl ⟨y, H.top y⟩

end OnlineMetricMatching.Tree.Hierarchy
