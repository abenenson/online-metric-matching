module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeCells

/-!
# Tree distance from the unshared edges at each scale

`dist_parent` and `dist_leaf` compute the length of an edge and the leaf
formula. `direct_bound` controls the extra jump from a terminal.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- Edge going up from scale i on the path to the root, when present. -/
def atScale (v : H.Vertex) (i : Fin N) : Option H.Vertex :=
  if H.ht v ≤ i.val then some (H.node i.val (H.site v)) else none

/-- Number of unshared edges, treating an absent edge separately. -/
def apart {α : Type*} (a b : Option α) : ℝ :=
  if a = b then 0 else if a = none ∨ b = none then 1 else 2

private theorem apart_tri {α : Type*} (a b c : Option α) :
    apart a c ≤ apart a b + apart b c := by
  unfold apart
  split_ifs <;> grind

/-- Sum of lengths on the two root paths after cancelling shared edges. -/
def dist (v w : H.Vertex) :=
  ∑ i : Fin N, (4 : ℝ) ^ i.val * apart (H.atScale v i) (H.atScale w i)

/-- Length of the incoming edge, with a harmless positive value at the root. -/
def len (v : H.Vertex) := (4 : ℝ) ^ H.ht v

theorem len_pos (v : H.Vertex) : 0 < H.len v := by unfold len; positivity

@[simp] theorem dist_self (v : H.Vertex) : H.dist v v = 0 := by simp [dist, apart]

theorem dist_symm (v w : H.Vertex) : H.dist v w = H.dist w v := by
  apply sum_congr rfl
  intro i _
  unfold apart
  split_ifs <;> grind

theorem dist_tri (u v w : H.Vertex) : H.dist u w ≤ H.dist u v + H.dist v w := by
  unfold dist
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (apart_tri _ _ _) (by positivity)

theorem dist_nonneg (v w : H.Vertex) : 0 ≤ H.dist v w := by
  linarith [H.dist_tri v w v, H.dist_self v, H.dist_symm v w]

theorem scale_node {k : ℕ} (hk : k ≤ N) (x : X) (i : Fin N) :
    H.atScale (H.node k x) i = if k ≤ i.val then some (H.node i.val x) else none := by
  unfold atScale
  rw [H.ht_node k x hk]
  split
  · rw [H.site_at x hk (by assumption)]
  · rfl

theorem dist_parent {v : H.Vertex} (hv : H.ht v < N) :
    H.dist v (H.parent v) = H.len v := by
  unfold dist
  rw [sum_eq_single_of_mem (⟨H.ht v, hv⟩ : Fin N) (mem_univ _)]
  · simp [atScale, H.ht_parent hv, apart, len]
  · intro i _ hi
    have ne : i.val ≠ H.ht v := fun he ↦ hi (Fin.ext he)
    unfold parent
    rw [H.scale_node hv]
    by_cases h : H.ht v ≤ i.val
    · simp [atScale, h, show H.ht v + 1 ≤ i.val by omega, apart]
    · simp [atScale, h, show ¬H.ht v + 1 ≤ i.val by omega, apart]

/-- On leaves each differing name contributes two edges of its scale. -/
theorem dist_leaf (x y : X) : H.dist (H.leaf x) (H.leaf y) =
    2 * ∑ i : Fin N, if H.name i x = H.name i y then 0 else (4 : ℝ) ^ i.val := by
  unfold dist leaf
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [H.scale_node (Nat.zero_le N), H.scale_node (Nat.zero_le N)]
  by_cases h : H.name i x = H.name i y <;>
    simp [apart, H.node_eq i.isLt, h, mul_comm]

theorem dist_zero {v w : H.Vertex} (h : H.dist v w = 0) : v = w := by
  have same (i : Fin N) : H.atScale v i = H.atScale w i := by
    have hn (j : Fin N) (_ : j ∈ univ) :
        0 ≤ (4 : ℝ) ^ j.val * apart (H.atScale v j) (H.atScale w j) := by
      unfold apart
      split_ifs <;> positivity
    have e := (sum_eq_zero_iff_of_nonneg hn).mp h i (mem_univ i)
    by_contra ne
    unfold apart at e
    rw [ite_eq_right ne] at e
    split at e <;> simp at e
  have bound (u t : H.Vertex) (he : ∀ i, H.atScale u i = H.atScale t i) :
      H.ht t ≤ H.ht u := by
    by_contra! lt
    have hu := lt.trans_le (H.present t).1
    have e := he ⟨H.ht u, hu⟩
    simp [atScale, not_le.mpr lt] at e
  have eq := le_antisymm (bound w v (fun i ↦ (same i).symm)) (bound v w same)
  by_cases hv : H.ht v < N
  · have e := same ⟨H.ht v, hv⟩
    have hw : H.node (H.ht v) (H.site w) = w := eq.symm ▸ H.node_site w
    simpa [atScale, hw, ← eq] using e
  · have he : H.ht v = N := le_antisymm (H.present v).1 (le_of_not_gt hv)
    rw [← H.node_site v, ← H.node_site w, ← eq, he]
    simp [node, label]

private theorem down (x : X) (k : ℕ) (hk : k ≤ N) :
    H.dist (H.node k x) (H.leaf x) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => simp [leaf]
  | succ k ih =>
    have he := H.dist_parent (v := H.node k x) (by rw [H.ht_node _ _ (by omega)]; omega)
    rw [H.parent_node _ (by omega), len, H.ht_node _ _ (by omega)] at he
    rw [pow_succ]
    have ht := H.dist_tri (H.node (k+1) x) (H.node k x) (H.leaf x)
    rw [H.dist_symm _ (H.node k x), he] at ht
    linarith [ih (by omega), pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]

/-- The incoming length of a terminal covers its direct extension. -/
theorem direct_bound {v : H.Vertex} {x : X} (h : H.Above v (H.leaf x)) :
    H.dist v (H.leaf x) ≤ H.len v := by
  have he := H.down x (H.ht v) (H.present v).1
  rw [(H.above_leaf _ _).mp h] at he
  exact he

end OnlineMetricMatching.PathAllocation.RouteTree
