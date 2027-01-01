module

public import OnlineMetricMatching.PathAllocation.Lift.LiftShrink

/-!
# Occupied cells, parents and sites

`RouteTree.Vertex` keeps the scale together with its name, so even an
unbranched sequence of cells contributes all its edges.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

/-- A refinement of the sites at each of the N scales. -/
structure RouteTree (X C : Type*) (N : ℕ) where
  pos : 0 < N
  name : Fin N → X → C
  nested : ∀ i j, i ≤ j → ∀ x y, name i x = name i y → name j x = name j y
  single : Function.Injective (name ⟨0, pos⟩)

namespace RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- The root has no scale name. -/
def label (i : ℕ) (x : X) : Option C :=
  if h : i < N then some (H.name ⟨i, h⟩ x) else none

/-- Range over sites excludes empty cells without requiring C to be finite. -/
def Vertex := Set.range (fun p : Fin (N+1) × X ↦ (p.1.val, H.label p.1.val p.2))

instance [Fintype X] : Fintype H.Vertex := by
  unfold Vertex
  exact Fintype.ofFinite _

/-- Level N is the root. Level zero consists of leaves. -/
def ht (v : H.Vertex) := v.val.1

/-- Occupied ancestor of a site, saturating at the root. -/
def node (i : ℕ) (x : X) : H.Vertex :=
  ⟨(min i N, H.label (min i N) x), ⟨(⟨min i N, by omega⟩, x), rfl⟩⟩

/-- Site leaf. -/
def leaf (x : X) := H.node 0 x

theorem ht_node (i : ℕ) (x : X) (hi : i ≤ N) : H.ht (H.node i x) = i := min_eq_left hi

@[simp] theorem ht_leaf (x : X) : H.ht (H.leaf x) = 0 := H.ht_node _ _ (Nat.zero_le _)

theorem present (v : H.Vertex) : H.ht v ≤ N ∧ ∃ x, H.node (H.ht v) x = v := by
  rcases v with ⟨_, ⟨⟨i,x⟩, rfl⟩⟩
  have hi := Nat.le_of_lt_succ i.isLt
  refine ⟨hi, x, Subtype.ext ?_⟩
  change (min i.val N, H.label (min i.val N) x) = (i.val, H.label i.val x)
  rw [min_eq_left hi]

/-- Any representative suffices to identify coarser names. -/
def site (v : H.Vertex) := (H.present v).2.choose

@[simp] theorem node_site (v : H.Vertex) : H.node (H.ht v) (H.site v) = v :=
  (H.present v).2.choose_spec

theorem node_eq {i : ℕ} (hi : i < N) (x y : X) :
    H.node i x = H.node i y ↔ H.name ⟨i,hi⟩ x = H.name ⟨i,hi⟩ y := by
  simp [node, Subtype.mk.injEq, min_eq_left hi.le, label, hi]

theorem leaf_injective : Function.Injective H.leaf := fun x y he ↦
  H.single ((H.node_eq H.pos x y).mp he)

theorem coarser {i j : ℕ} {x y : X} (h : i ≤ j) (e : H.node i x = H.node i y) :
    H.node j x = H.node j y := by
  by_cases hj : j < N
  · have hi := h.trans_lt hj
    exact (H.node_eq hj x y).mpr (H.nested _ _ h x y ((H.node_eq hi x y).mp e))
  · simp [node, min_eq_right (le_of_not_gt hj), label]

theorem site_at {i j : ℕ} (x : X) (hi : i ≤ N) (h : i ≤ j) :
    H.node j (H.site (H.node i x)) = H.node j x := by
  apply H.coarser h
  simpa only [H.ht_node i x hi] using H.node_site (H.node i x)

/-- Inclusive ancestor relation. -/
def Above (w v : H.Vertex) := H.ht v ≤ H.ht w ∧ H.node (H.ht w) (H.site v) = w

theorem above_self (v : H.Vertex) : H.Above v v := ⟨le_rfl, H.node_site v⟩

theorem above_node (w : H.Vertex) {i : ℕ} (x : X) (hi : i ≤ N) :
    H.Above w (H.node i x) ↔ i ≤ H.ht w ∧ H.node (H.ht w) x = w := by
  unfold Above
  rw [H.ht_node _ _ hi]
  by_cases h : i ≤ H.ht w
  · rw [H.site_at x hi h]
  · simp [h]

theorem above_leaf (w : H.Vertex) (x : X) :
    H.Above w (H.leaf x) ↔ H.node (H.ht w) x = w := by
  simp [leaf, H.above_node w x (Nat.zero_le N)]

theorem above_trans {u v w : H.Vertex} (hu : H.Above u v) (hv : H.Above v w) :
    H.Above u w := by
  refine ⟨hv.1.trans hu.1, ?_⟩
  have he := H.coarser hu.1 (hv.2.trans (H.node_site v).symm)
  exact he.trans hu.2

theorem above_unique {u v w : H.Vertex} (hu : H.Above u w) (hv : H.Above v w)
    (he : H.ht u = H.ht v) : u = v :=
  hu.2.symm.trans (by rw [he, hv.2])

/-- The parent of the root is itself. -/
def parent (v : H.Vertex) := H.node (H.ht v + 1) (H.site v)

theorem parent_node {i : ℕ} (x : X) (hi : i ≤ N) :
    H.parent (H.node i x) = H.node (i+1) x := by
  unfold parent
  rw [H.ht_node _ _ hi, H.site_at x hi (Nat.le_succ _)]

theorem ht_parent {v : H.Vertex} (hv : H.ht v < N) :
    H.ht (H.parent v) = H.ht v + 1 := H.ht_node _ _ hv

theorem parent_above {v : H.Vertex} (hv : H.ht v < N) : H.Above (H.parent v) v :=
  ⟨by rw [H.ht_parent hv]; omega, by rw [H.ht_parent hv]; rfl⟩

theorem above_parent {w v : H.Vertex} (h : H.Above w v) (lt : H.ht v < H.ht w) :
    H.Above w (H.parent v) := by
  have hv := lt.trans_le (H.present w).1
  exact (H.above_node w _ hv).mpr ⟨lt, h.2⟩

/-- Two children sharing a site must coincide. -/
theorem sibling_unique {u v : H.Vertex} (hu : H.ht u < N) (hv : H.ht v < N)
    (h : H.parent u = H.parent v) {x : X}
    (hx : H.Above u (H.leaf x)) (hy : H.Above v (H.leaf x)) : u = v := by
  apply H.above_unique hx hy
  have he := congrArg H.ht h
  rw [H.ht_parent hu, H.ht_parent hv] at he
  omega

variable [Nonempty X]

/-- Common root, including when there is only one site. -/
def root := H.node N (Classical.arbitrary X)

@[simp] theorem ht_root : H.ht H.root = N := H.ht_node _ _ le_rfl

@[simp] theorem node_top (x : X) : H.node N x = H.root := by
  simp [node, root, label]

theorem ne_root (v : H.Vertex) : v ≠ H.root ↔ H.ht v < N := by
  have he := H.present v
  constructor
  · intro h
    by_contra! hn
    have e := le_antisymm he.1 hn
    apply h
    exact (H.node_site v).symm.trans (by rw [e, H.node_top])
  · rintro h rfl
    simp at h

theorem root_above (v : H.Vertex) : H.Above H.root v := by
  unfold Above
  rw [H.ht_root, H.node_top]
  exact ⟨(H.present v).1, rfl⟩

end RouteTree
end OnlineMetricMatching.PathAllocation
