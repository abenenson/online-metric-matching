module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.VertexSlots

/-!
# Geometry at numeric addresses

`above_of_key`, `cell_of_key`, `parent_of_key` and `dist_of_key` use the stored
columns. Only comparisons at real scales require name equality. The root
has no name and its path contains no edges.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.VertexSlots

open scoped Classical

variable {X C : Type} [Fintype X] {N : ℕ} (H : RouteTree X C N)
  (sites : Fin (Fintype.card X) ≃ X)

/-- Same cell at a specified height, with the root handled separately. -/
def Same (i : ℕ) (x y : X) : Prop :=
  if h : i < N then H.name ⟨i, h⟩ x = H.name ⟨i, h⟩ y else True

omit [Fintype X] in
theorem node_eq_iff (i : ℕ) (x y : X) : H.node i x = H.node i y ↔ Same H i x y := by
  by_cases hi : i < N
  · simpa [Same, hi] using H.node_eq hi x y
  · simp [Same, hi, RouteTree.node, min_eq_right (le_of_not_gt hi), RouteTree.label]

/-- Each operand contributes its edge when present, except for a shared edge. -/
def edgeCount (a b r : ℕ) (same : Prop) : ℝ :=
  if a ≤ r then
    if b ≤ r then (if same then 0 else 2) else 1
  else if b ≤ r then 1 else 0

variable {i k : ℕ} {j l : Fin (Fintype.card X)} {v w : H.Vertex}

omit [Fintype X] in
theorem dist_node (hi : i ≤ N) (hk : k ≤ N) (x y : X) :
    H.dist (H.node i x) (H.node k y) =
      ∑ r : Fin N, (4 : ℝ) ^ r.val * edgeCount i k r.val (H.name r x = H.name r y) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [H.scale_node hi, H.scale_node hk]
  by_cases ha : i ≤ r.val <;> by_cases hb : k ≤ r.val <;>
    simp [edgeCount, RouteTree.apart, ha, hb, H.node_eq r.isLt]

/-- The stored site and the abstract choice agree at every height used on the path. -/
theorem site_eq (v : H.Vertex) {r : ℕ} (hr : H.ht v ≤ r) :
    H.node r (H.site v) = H.node r (sites (first H sites v)) :=
  H.coarser hr ((H.node_site v).trans (node_first H sites v).symm)

/-- The incoming length reads just the row. -/
theorem len_of_key (hv : (slots H sites).key v = i * Fintype.card X + j.val) :
    H.len v = (4 : ℝ) ^ i := by
  rw [RouteTree.len, ((key_eq_iff H sites v).mp hv).1]

/-- Any key has a valid row and decodes to the node at its column. -/
theorem decode (hv : (slots H sites).key v = i * Fintype.card X + j.val) :
    i ≤ N ∧ v = H.node i (sites j) := by
  obtain ⟨rfl, rfl⟩ := (key_eq_iff H sites v).mp hv
  exact ⟨(H.present v).1, (node_first H sites v).symm⟩

theorem cell_of_key (hv : (slots H sites).key v = i * Fintype.card X + j.val) (x : X) :
    H.cell v x ↔ Same H i x (sites j) := by
  rw [RouteTree.cell, H.above_leaf, ((key_eq_iff H sites v).mp hv).1,
    (decode H sites hv).2, node_eq_iff]

/-- The root is its own parent. All other rows advance once. -/
theorem parent_of_key (hv : (slots H sites).key v = i * Fintype.card X + j.val) :
    H.parent v = H.node (min (i + 1) N) (sites j) := by
  obtain ⟨hi, rfl⟩ := decode H sites hv
  rw [H.parent_node _ hi]
  simp [RouteTree.node]

theorem above_of_key (hw : (slots H sites).key w = k * Fintype.card X + l.val)
    (hv : (slots H sites).key v = i * Fintype.card X + j.val) :
    H.Above w v ↔ i ≤ k ∧ Same H k (sites j) (sites l) := by
  obtain ⟨hi, rfl⟩ := decode H sites hv
  rw [H.above_node _ _ hi, ((key_eq_iff H sites w).mp hw).1,
    (decode H sites hw).2, node_eq_iff]

/-- Test the parent relation without finding the parent's least column. -/
theorem parent_eq_of_key (hv : (slots H sites).key v = i * Fintype.card X + j.val)
    (hw : (slots H sites).key w = k * Fintype.card X + l.val) :
    H.parent v = w ↔ min (i + 1) N = k ∧ Same H k (sites j) (sites l) := by
  rw [parent_of_key H sites hv, (decode H sites hw).2, ← node_eq_iff]
  constructor
  · intro h
    have e := congrArg H.ht h
    rw [H.ht_node _ _ (min_le_right _ _), H.ht_node _ _ (decode H sites hw).1] at e
    exact ⟨e, e ▸ h⟩
  · rintro ⟨e, h⟩
    rwa [e]

/-- Distance on two active keys. The summands need only the rows and name comparisons. -/
theorem dist_of_key (hv : (slots H sites).key v = i * Fintype.card X + j.val)
    (hw : (slots H sites).key w = k * Fintype.card X + l.val) :
    H.dist v w = ∑ r : Fin N, (4 : ℝ) ^ r.val *
      edgeCount i k r.val (H.name r (sites j) = H.name r (sites l)) := by
  obtain ⟨hi, rfl⟩ := decode H sites hv
  obtain ⟨hk, rfl⟩ := decode H sites hw
  exact dist_node H hi hk _ _

variable [Nonempty X]

/-- Test a flat address in the range used by a guarded array sum. -/
theorem filled_addr_iff {a : ℕ} (ha : a < (slots H sites).size) :
    (∃ v, (slots H sites).key v = a) ↔
      Active H sites (a / Fintype.card X) ⟨a % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩ := by
  have hi : a / Fintype.card X ≤ N :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr ha)
  simpa only [Nat.div_add_mod'] using filled_iff H sites hi
    (j := ⟨a % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩)

end OnlineMetricMatching.PathAllocation.VertexSlots
