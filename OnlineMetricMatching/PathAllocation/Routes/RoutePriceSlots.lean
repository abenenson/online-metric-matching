module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeRoutes
public import OnlineMetricMatching.PathAllocation.Charge.RowChargeSum

/-!
# Route tree edges in the rectangular row array

`sum_slots` removes padding, whereas `sum_visits` selects one edge per level.
The latter reduces the descendant bound to a geometric sum. `row_distance`
counts both sides of each split and pays for every dead edge on the path.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- Embed each nonroot vertex at its own height. The unused root maps to level zero. -/
def slot : H.Vertex ↪ Fin N × H.Vertex where
  toFun v := (⟨H.ht v % N, Nat.mod_lt _ H.pos⟩, v)
  inj' := fun _ _ h ↦ congrArg Prod.snd h

@[simp] theorem slot_vertex (v : H.Vertex) : (H.slot v).2 = v := rfl

theorem slot_height {v : H.Vertex} (hv : H.ht v < N) : (H.slot v).1.val = H.ht v :=
  Nat.mod_eq_of_lt hv

/-- Incidence of a site with a slot. All padding has zero incidence. -/
def slotVisit (e : Fin N × H.Vertex) (y : X) : ℝ :=
  if H.node e.1.val y = e.2 then 1 else 0

variable [Fintype X]

/-- A sum over all slots with vanishing padding is exactly the nonroot edge sum. -/
theorem sum_slots [Nonempty X] (F : Fin N × H.Vertex → ℝ)
    (hz : ∀ e, H.ht e.2 ≠ e.1.val → F e = 0) :
    ∑ e, F e = ∑ v ∈ univ.erase H.root, F (H.slot v) := by
  rw [← sum_map]
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  apply hz
  intro h
  have hv := h.trans_lt e.1.isLt
  exact he (mem_map.mpr ⟨e.2, mem_erase.mpr ⟨(H.ne_root _).mpr hv, mem_univ _⟩,
    Prod.ext (Fin.ext ((H.slot_height hv).trans h)) rfl⟩)

/-- Restrict a weighted sum to the path of a site. -/
theorem sum_visits (y : X) (F : Fin N × H.Vertex → ℝ) :
    ∑ e, F e * H.slotVisit e y = ∑ i : Fin N, F (i, H.node i.val y) := by
  rw [Fintype.sum_prod_type]
  simp [slotVisit, mul_ite]

private theorem crossing_sum (a b : H.Vertex) :
    ∑ v, RowCharge.crossing a b v = if a = b then 0 else 2 := by
  have step (v : H.Vertex) : RowCharge.crossing a b v =
      (if b = v then 1 else 0) + if v = a then (if a = b then -1 else 1) else 0 := by
    unfold RowCharge.crossing
    split_ifs <;> grind
  simp only [step, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  split <;> norm_num

/-- The distance identity used by the row, including duplicate unary levels. -/
theorem row_distance (x y : X) :
    ∑ e : Fin N × H.Vertex, (4 : ℝ) ^ e.1.val *
      RowCharge.crossing (H.node e.1.val x) (H.node e.1.val y) e.2 =
      H.dist (H.leaf x) (H.leaf y) := by
  rw [Fintype.sum_prod_type, H.dist_leaf, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← mul_sum, H.crossing_sum]
  by_cases h : H.name i x = H.name i y <;> simp [H.node_eq i.isLt, h, mul_comm]

/-- Dead edges on the entire path, including the leaf if dead. -/
def deadPath (S : Finset X) (y : X) :=
  ((H.dead S).filter fun w ↦ H.Above w (H.leaf y)).map H.slot

/-- Only strict dead ancestors enter the discount. -/
def slotAncestors (S : Finset X) (e : Fin N × H.Vertex) :=
  (H.lost S e.2).map H.slot

theorem ancestors_inside (S : Finset X) (e : Fin N × H.Vertex) (y : X)
    (he : H.slotVisit e y = 1) : H.slotAncestors S e ⊆ H.deadPath S y := by
  have hn : H.node e.1.val y = e.2 := by simpa [slotVisit] using he
  have ha : H.Above e.2 (H.leaf y) := by
    rw [← hn, H.above_leaf, H.ht_node _ _ e.1.isLt.le]
  apply map_subset_map.mpr
  intro w hw
  obtain ⟨hd, hw, _⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hd, H.above_trans hw ha⟩

private theorem shorter_sum (k : ℕ) (hk : k ≤ N) :
    ∑ i : Fin N, (if i.val < k then (4 : ℝ) ^ i.val else 0) ≤ (4 : ℝ) ^ k / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then (4 : ℝ) ^ i else 0), ← sum_filter,
    show (range N).filter (· < k) = range k by ext; simp; omega]
  clear hk
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, pow_succ]; linarith

/-- The strict descendants on the path cost at most a third of the incoming edge. -/
theorem below_slot (S : Finset X) (y : X) (a : Fin N × H.Vertex) :
    ∑ e, (if a ∈ H.slotAncestors S e then
      (4 : ℝ) ^ e.1.val * H.slotVisit e y else 0) ≤ (4 : ℝ) ^ a.1.val / 3 := by
  simp_rw [← ite_zero_mul]
  rw [H.sum_visits]
  apply le_trans _ (shorter_sum a.1.val a.1.isLt.le)
  refine sum_le_sum fun i _ ↦ ?_
  split
  · rename_i h
    obtain ⟨w, hw, rfl⟩ := mem_map.mp h
    obtain ⟨hd, _, hl⟩ := mem_filter.mp hw
    rw [H.ht_node _ _ i.isLt.le] at hl
    rw [H.slot_height (mem_filter.mp hd).2.1, ite_eq_left hl]
  · split <;> positivity

/-- Every dead edge visited by the destination crosses away from any live site. -/
theorem dead_separates (S : Finset X) (y : X) (s : S) :
    ∑ a ∈ H.deadPath S y, (4 : ℝ) ^ a.1.val ≤ H.dist (H.leaf y) (H.leaf s) := by
  rw [← H.row_distance]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_map.mp ha
    obtain ⟨hd, ha⟩ := mem_filter.mp hw
    obtain ⟨hv, hn⟩ := (mem_filter.mp hd).2
    have ne : H.node (H.ht w) s ≠ w := fun he ↦
      hn ⟨H.leaf s, mem_image_of_mem H.leaf s.property, (H.above_leaf _ _).mpr he⟩
    rw [H.slot_height hv, H.slot_vertex, (H.above_leaf _ _).mp ha]
    simp [RowCharge.crossing, ne]
  · intro e _ _
    apply mul_nonneg (by positivity)
    unfold RowCharge.crossing
    split_ifs <;> norm_num

end OnlineMetricMatching.PathAllocation.RouteTree
