module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeRoutes

/-!
# The price lift on a leveled hierarchy

`liftData`, `childBalance` and `restriction` connect the occupied cells to
the lift and shrinkage inequalities. The offer table and count laws are
external inputs. No balance between parent and child laws is assumed.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

variable [Fintype X] [Nonempty X] {O K : Type*}

/-- The tree of all occupied cells, equipped with the given count tails. -/
def tree (mass : ℝ) (tail : H.Vertex → K → ℝ) : LiftTree H.Vertex K where
  root := H.root
  parent := H.parent
  len := H.len
  dist := H.dist
  tail := tail
  mass := mass

omit [Nonempty X] in
/-- The live set changes discounts and allowed endpoints only. -/
def state (J : ℕ) (P : H.Offers O) (S : Finset X) : LiftState H.Vertex O (H.Vertex ⊕ X) where
  S := H.support S
  dead := H.dead S
  count v := (H.lost S v).card
  routes := H.routes J P S

/-- Children exclude the root's formal self-loop. -/
def children (w : H.Vertex) :=
  (univ.erase H.root).filter fun v ↦ H.parent v = w

theorem mem_children {w v : H.Vertex} :
    v ∈ H.children w ↔ H.ht v < N ∧ H.parent v = w := by
  simp [children, H.ne_root]

/-- A site in a nonleaf cell belongs to exactly one child. -/
theorem child_unique {w : H.Vertex} (hw : 0 < H.ht w) {x : X}
    (ha : H.Above w (H.leaf x)) :
    ∃! v, v ∈ H.children w ∧ H.Above v (H.leaf x) := by
  have hi : H.ht w - 1 < N := by have := (H.present w).1; omega
  let v := H.node (H.ht w - 1) x
  have hv : H.ht v < N := by unfold v; rw [H.ht_node _ _ hi.le]; exact hi
  have hp : H.parent v = w := by
    unfold v
    rw [H.parent_node x hi.le, Nat.sub_add_cancel hw]
    exact (H.above_leaf w x).mp ha
  have hx : H.Above v (H.leaf x) := by
    unfold v
    rw [H.above_leaf, H.ht_node _ _ hi.le]
  refine ⟨v, ⟨H.mem_children.mpr ⟨hv, hp⟩, hx⟩, ?_⟩
  rintro u ⟨hu, ha'⟩
  obtain ⟨hlt, he⟩ := H.mem_children.mp hu
  exact H.sibling_unique hlt hv (he.trans hp.symm) ha' hx

theorem no_children {w : H.Vertex} (hw : H.ht w = 0) : H.children w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hlt, he⟩ := H.mem_children.mp hv
  rw [← he, H.ht_parent hlt] at hw
  omega

/-- Amount remaining in a cell according to the free amounts at sites. -/
def amount (free : X → ℝ) (w : H.Vertex) :=
  ∑ x, if H.Above w (H.leaf x) then free x else 0

/-- Site membership, in the form used by the prefix count laws. -/
def cell (v : H.Vertex) (x : X) := H.Above v (H.leaf x)

omit [Fintype X] in
theorem root_cell (x : X) : H.cell H.root x := H.root_above _

omit [Fintype X] [Nonempty X] in
theorem cell_node (i : Fin N) (x y : X) :
    H.cell (H.node i.val x) y ↔ H.name i y = H.name i x := by
  unfold cell
  rw [H.above_leaf, H.ht_node _ _ i.isLt.le, H.node_eq i.isLt]

omit [Fintype X] [Nonempty X] in
theorem cell_leaf (x y : X) : H.cell (H.leaf x) y ↔ y = x := by
  unfold cell
  rw [H.above_leaf, H.ht_leaf]
  exact H.leaf_injective.eq_iff

theorem child_sum {w : H.Vertex} (hw : 0 < H.ht w) (x : X) (a : ℝ) :
    (∑ v ∈ H.children w, if H.Above v (H.leaf x) then a else 0) =
      if H.Above w (H.leaf x) then a else 0 := by
  by_cases h : H.Above w (H.leaf x)
  · obtain ⟨v, ⟨hv, hx⟩, unique⟩ := H.child_unique hw h
    rw [sum_eq_single_of_mem v hv, ite_eq_left hx, ite_eq_left h]
    exact fun u hu hn ↦ ite_eq_right fun ha ↦ hn (unique u ⟨hu, ha⟩)
  · rw [ite_eq_right h]
    refine sum_eq_zero fun u hu ↦ ite_eq_right fun ha ↦ h ?_
    obtain ⟨hlt, he⟩ := H.mem_children.mp hu
    rw [← he]
    exact H.above_trans (H.parent_above hlt) ha

theorem sum_children (free : X → ℝ) {w : H.Vertex} (hw : 0 < H.ht w) :
    ∑ v ∈ H.children w, H.amount free v = H.amount free w := by
  unfold amount
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ H.child_sum hw x (free x)

variable {mass : ℝ} {tail : H.Vertex → K → ℝ} {J : ℕ} {P : H.Offers O} {S S' : Finset X}

theorem mem_edges {v : H.Vertex} :
    v ∈ (H.tree mass tail).edges ↔ H.ht v < N := by
  simp [LiftTree.edges, tree, H.ne_root]

theorem filter_children (mass : ℝ) (tail : H.Vertex → K → ℝ) (w : H.Vertex)
    [DecidablePred (fun v ↦ (H.tree mass tail).parent v = w)] :
    ((H.tree mass tail).edges.filter fun v ↦ (H.tree mass tail).parent v = w) =
      H.children w := by
  ext v
  rw [mem_filter, H.mem_edges, H.mem_children]
  rfl

/-- Pointwise child balance, independent of the prefix law. -/
theorem child_mark (mass : ℝ) (tail : H.Vertex → K → ℝ) (w : H.Vertex) (x : X) :
    (∑ v ∈ (H.tree mass tail).edges with (H.tree mass tail).parent v = w,
      if H.cell v x then (1 : ℝ) else 0) ≤ if H.cell w x then 1 else 0 := by
  rw [H.filter_children]
  rcases Nat.eq_zero_or_pos (H.ht w) with hw | hw
  · rw [H.no_children hw, sum_empty]
    split <;> norm_num
  · exact (H.child_sum hw x 1).le

/-- Lift geometry from the names, bounded tails and elementary offer facts.
This does not require either coverage or any relation between count laws. -/
theorem liftData (S : Finset X) (hm : 0 ≤ mass)
    (ht : ∀ v, H.ht v < N → ∀ i, tail v i ∈ Set.Icc (0 : ℝ) 1)
    (hp : H.OfferFacts J P) : LiftData (H.tree mass tail) (H.state J P S) J := by
  refine ⟨⟨H.dist_self, H.dist_tri, H.dist_symm, fun v _ ↦ H.len_pos v,
    fun _ hv ↦ (H.dist_parent (H.mem_edges.mp hv)).le,
    fun v hv ↦ ht v (H.mem_edges.mp hv), hm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (H.lost S H.root).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have he := (mem_filter.mp hw).2.2
    rw [H.ht_root] at he
    exact (H.present w).1.not_gt he
  · intro v hv
    have e := H.lost_child S (H.mem_edges.mp hv)
    by_cases hd : H.parent v ∈ H.dead S <;> simpa only [tree, state, hd, ↓reduceIte] using e
  · exact fun v hv ↦ H.routes_valid J P S hp (H.mem_edges.mp hv)
  · exact fun v _ ↦ H.routes_bound J P S v
  · exact fun _ _ _ ht ↦ H.lost_gap S ht
  · intro t
    apply le_trans _ (H.multiplicity J t (H.tree mass tail).edges)
    apply Finset.card_le_card
    intro v hv
    simp only [mem_filter] at hv ⊢
    exact hv

/-- Shrinking the set of available sites gives the exact restriction
relation, including simultaneous loss of all extensions at some terminals. -/
theorem restriction (mass : ℝ) (tail : H.Vertex → K → ℝ) (J : ℕ) (P : H.Offers O)
    (hs : S' ⊆ S) :
    LiftRestriction (H.tree mass tail) (H.state J P S) (H.state J P S') H.Above := by
  refine ⟨image_mono H.leaf hs, fun v ↦ card_le_card (H.lost_mono hs v),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro v _ i t d
  change (t,t) ∈ (H.routes J P S v).path i → (t,d) ∈ (H.routes J P S v).path i
  cases i <;> simp

variable [Fintype K]

/-- The only count identities needed are per-site means and total mass. -/
structure Means (mass : ℝ) (tail : H.Vertex → K → ℝ) (free : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ free x
  total : mass = ∑ x, free x
  cell : ∀ v, H.ht v < N → ∑ i, tail v i = H.amount free v

theorem mean_eq {free : X → ℝ} (h : H.Means mass tail free) (v : H.Vertex) :
    (H.tree mass tail).mean v = H.amount free v := by
  by_cases hv : v = H.root
  · subst v
    simp [LiftTree.mean, tree, amount, H.root_above, h.total]
  · have ht := (H.ne_root v).mp hv
    rw [LiftTree.mean_edge (H.mem_edges.mpr ht)]
    exact h.cell v ht

/-- The upper balance is an equality at each internal vertex, including
the root and every unary vertex. At leaves the left side is zero. -/
theorem childBalance {free : X → ℝ} (h : H.Means mass tail free) :
    ChildBalance (H.tree mass tail) 0 := by
  intro w
  rw [H.filter_children]
  simp only [H.mean_eq h, Pi.zero_apply, add_zero]
  rcases Nat.eq_zero_or_pos (H.ht w) with hw | hw
  · rw [H.no_children hw, sum_empty]
    exact sum_nonneg fun x _ ↦ by split; exact h.nonneg x; exact le_rfl
  · exact (H.sum_children free hw).le

end OnlineMetricMatching.PathAllocation.RouteTree
