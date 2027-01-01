module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayScanSumsSlots
public import OnlineMetricMatching.PathAllocation.Routes.RouteTree

/-!
# Numeric addresses of occupied cells

Each row is a height, including the root row. Each occupied cell keeps only
its first site. `filled_iff` detects these columns by comparing earlier sites.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.VertexSlots

open Finset LocalArrays
open scoped Classical

variable {X C : Type} [Fintype X] {N : ℕ} (H : RouteTree X C N)
  (sites : Fin (Fintype.card X) ≃ X)

theorem occupied (v : H.Vertex) :
    (univ.filter fun j ↦ H.cell v (sites j)).Nonempty := by
  obtain ⟨x, hx⟩ := (H.present v).2
  refine ⟨sites.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rwa [RouteTree.cell, H.above_leaf, sites.apply_symm_apply]

/-- First column occupied by this vertex. -/
def first (v : H.Vertex) : Fin (Fintype.card X) :=
  (univ.filter fun j ↦ H.cell v (sites j)).min' (occupied H sites v)

theorem first_cell (v : H.Vertex) : H.cell v (sites (first H sites v)) :=
  (mem_filter.mp (min'_mem _ (occupied H sites v))).2

theorem first_le (v : H.Vertex) {j : Fin (Fintype.card X)} (h : H.cell v (sites j)) :
    first H sites v ≤ j :=
  min'_le (univ.filter fun t ↦ H.cell v (sites t)) j (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Rebuild the vertex from the two coordinates alone. -/
theorem node_first (v : H.Vertex) : H.node (H.ht v) (sites (first H sites v)) = v :=
  (H.above_leaf _ _).mp (first_cell H sites v)

/-- Row-major layout with one extra row for the root. -/
def slots : Slots H.Vertex where
  size := (N + 1) * Fintype.card X
  key v := H.ht v * Fintype.card X + (first H sites v).val
  bounded v := Slots.row_lt (Nat.lt_succ_of_le (H.present v).1) (first H sites v).isLt
  injective := by
    intro v w h
    have hr : H.ht v = H.ht w := by
      simpa only [Slots.row_div _ (first H sites _).isLt] using
        congrArg (· / Fintype.card X) h
    have hc : first H sites v = first H sites w := by
      apply Fin.ext
      simpa only [Slots.row_mod _ (first H sites _).isLt] using
        congrArg (· % Fintype.card X) h
    exact (node_first H sites v).symm.trans (by rw [hr, hc, node_first])

theorem size : (slots H sites).size = (N + 1) * Fintype.card X := rfl

theorem key (v : H.Vertex) :
    (slots H sites).key v = H.ht v * Fintype.card X + (first H sites v).val := rfl

theorem key_div (v : H.Vertex) : (slots H sites).key v / Fintype.card X = H.ht v :=
  Slots.row_div _ (first H sites v).isLt

theorem key_mod (v : H.Vertex) :
    (slots H sites).key v % Fintype.card X = (first H sites v).val :=
  Slots.row_mod _ (first H sites v).isLt

theorem key_eq_key (v w : H.Vertex) :
    (slots H sites).key v = (slots H sites).key w ↔ v = w :=
  (slots H sites).injective.eq_iff

variable {i : ℕ} {j : Fin (Fintype.card X)}

theorem key_eq_iff (v : H.Vertex) :
    (slots H sites).key v = i * Fintype.card X + j.val ↔
      H.ht v = i ∧ first H sites v = j := by
  constructor
  · intro h
    constructor
    · rw [← key_div H sites v, h, Slots.row_div _ j.isLt]
    · apply Fin.ext
      rw [← key_mod H sites v, h, Slots.row_mod _ j.isLt]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The column survives exactly when no earlier site has the same node. -/
def Active (i : ℕ) (j : Fin (Fintype.card X)) : Prop :=
  ∀ t < j, H.node i (sites t) ≠ H.node i (sites j)

/-- The first column for a given node is the least site with that same node. -/
theorem first_node_iff (hi : i ≤ N) (x : X) :
    first H sites (H.node i x) = j ↔
      H.node i (sites j) = H.node i x ∧ ∀ t < j, H.node i (sites t) ≠ H.node i x := by
  have cell (t) : H.cell (H.node i x) (sites t) ↔ H.node i (sites t) = H.node i x := by
    rw [RouteTree.cell, H.above_leaf, H.ht_node _ _ hi]
  have hit := (cell _).mp (first_cell H sites (H.node i x))
  constructor
  · rintro rfl
    exact ⟨hit, fun t ht he ↦ ht.not_ge (first_le H sites _ ((cell t).mpr he))⟩
  · rintro ⟨he, hn⟩
    exact le_antisymm (first_le H sites _ ((cell j).mpr he))
      (le_of_not_gt fun lt ↦ hn _ lt hit)

theorem key_node_iff (hi : i ≤ N) (x : X) :
    (slots H sites).key (H.node i x) = i * Fintype.card X + j.val ↔
      H.node i (sites j) = H.node i x ∧ Active H sites i j := by
  rw [key_eq_iff, H.ht_node _ _ hi, and_iff_right rfl, first_node_iff H sites hi]
  unfold Active
  exact and_congr_right fun h ↦ by rw [h]

/-- A key determines both the occupied cell and the minimality of its column. -/
theorem key_iff (hi : i ≤ N) (v : H.Vertex) :
    (slots H sites).key v = i * Fintype.card X + j.val ↔
      v = H.node i (sites j) ∧ Active H sites i j := by
  constructor
  · intro h
    obtain ⟨hr, hc⟩ := (key_eq_iff H sites v).mp h
    have he := node_first H sites v
    rw [hr, hc] at he
    exact ⟨he.symm, ((key_node_iff H sites hi _).mp (he.symm ▸ h)).2⟩
  · rintro ⟨rfl, ha⟩
    exact (key_node_iff H sites hi _).mpr ⟨rfl, ha⟩

theorem filled_iff (hi : i ≤ N) :
    (∃ v, (slots H sites).key v = i * Fintype.card X + j.val) ↔ Active H sites i j := by
  simp only [key_iff H sites hi, exists_eq_left]

theorem key_leaf (j : Fin (Fintype.card X)) :
    (slots H sites).key (H.leaf (sites j)) = j.val := by
  have ha : Active H sites 0 j :=
    fun t ht h ↦ ht.ne (sites.injective (H.leaf_injective h))
  simpa [RouteTree.leaf] using
    (key_node_iff H sites (Nat.zero_le N) (sites j) (j := j)).mpr ⟨rfl, ha⟩

/-- Restrict to incoming edges while retaining all physical addresses. -/
def nonroot : Slots {v : H.Vertex // H.ht v < N} :=
  (slots H sites).restrict fun v ↦ H.ht v < N

theorem nonroot_key (v : {v : H.Vertex // H.ht v < N}) :
    (nonroot H sites).key v = (slots H sites).key v.val := rfl

theorem nonroot_filled_iff (hi : i ≤ N) :
    (∃ v, (nonroot H sites).key v = i * Fintype.card X + j.val) ↔
      i < N ∧ Active H sites i j := by
  simp only [nonroot_key, key_iff H sites hi, exists_and_right]
  have hh := H.ht_node i (sites j) hi
  exact and_congr_left fun _ ↦
    ⟨fun ⟨v, hv⟩ ↦ (congrArg H.ht hv |>.trans hh) ▸ v.property,
      fun h ↦ ⟨⟨_, hh.symm ▸ h⟩, rfl⟩⟩

variable [Nonempty X]

theorem active_root : Active H sites N j ↔ j.val = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨0, Fintype.card_pos⟩ (Nat.pos_of_ne_zero hn) (by simp)
  · intro h t ht
    exact False.elim ((Nat.not_lt_zero t.val) (h ▸ (show t.val < j.val from ht)))

theorem key_root : (slots H sites).key H.root = N * Fintype.card X := by
  let z : Fin (Fintype.card X) := ⟨0, Fintype.card_pos⟩
  exact (key_iff H sites le_rfl H.root (j := z)).mpr
    ⟨(H.node_top _).symm, (active_root H sites).mpr rfl⟩

end OnlineMetricMatching.PathAllocation.VertexSlots
