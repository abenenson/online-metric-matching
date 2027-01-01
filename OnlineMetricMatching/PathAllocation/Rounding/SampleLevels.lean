module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleSwap
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTreeCell

/-!
# Ensemble levels on a sampled route tree

`RouteTree.leafMetric` keeps the tree metric explicit so that physical costs
and ensemble costs can be compared on the same sites. `RouteTree.levels`
names each occupied node by its first leaf in the supplied enumeration.
`SampleTree.cost_le_tree` transfers any labelled assignment back to the sites.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

namespace RouteTree

variable {X : Type} {C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- Restrict the path distance to the leaves, without installing an instance on sites. -/
@[instance_reducible] def leafMetric : MetricSpace X where
  dist x y := H.dist (H.leaf x) (H.leaf y)
  dist_self x := H.dist_self _
  dist_comm x y := H.dist_symm _ _
  dist_triangle x y z := H.dist_tri _ _ _
  eq_of_dist_eq_zero h := H.leaf_injective (H.dist_zero h)

/-- The metric used by the ensemble charges exactly the route distance. -/
theorem leafMetric_dist (x y : X) :
    H.leafMetric.dist x y = H.dist (H.leaf x) (H.leaf y) := rfl

/-- Count only the heights at which the paths have not yet met. -/
theorem leafMetric_sum (x y : X) :
    H.leafMetric.dist x y =
      2 * ∑ i : Fin N with H.node i.val x ≠ H.node i.val y, (4 : ℝ)^i.val := by
  rw [H.leafMetric_dist, H.dist_leaf, sum_filter]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp [H.node_eq i.isLt, ite_not]

/-- At and beyond the top all sites have the same node. -/
theorem node_common {h : ℕ} (hh : N ≤ h) (x y : X) : H.node h x = H.node h y := by
  simp [node, min_eq_right hh, label]

/-- Above the meeting height all lengths cancel. The remaining geometric sum
costs at most twice the length of its largest possible edge on each path. -/
theorem leafMetric_diam {h : ℕ} {x y : X} (he : H.node (h+1) x = H.node (h+1) y) :
    H.leafMetric.dist x y ≤ 4 * 4^h := by
  rw [H.leafMetric_sum]
  have hp : 0 ≤ (4 : ℝ)^h := by positivity
  have hs := length_sum_le (univ.filter fun i : Fin N ↦ H.node i.val x ≠ H.node i.val y)
    hp fun i hi ↦ pow_le_pow_right₀ (by norm_num)
      (le_of_not_gt fun hl ↦ (mem_filter.mp hi).2 (H.coarser hl he))
  linarith

/-- Distinct nodes at height h force both paths to pay for the h-edge. -/
theorem leafMetric_sep {h : ℕ} {x y : X} (hne : H.node h x ≠ H.node h y) :
    4 * (4 : ℝ)^h ≤ 2 * H.leafMetric.dist x y := by
  have hh : h < N := lt_of_not_ge fun he ↦ hne (H.node_common he x y)
  rw [H.leafMetric_sum]
  have hs := single_le_sum (f := fun i : Fin N ↦ (4 : ℝ)^i.val)
    (s := univ.filter fun i : Fin N ↦ H.node i.val x ≠ H.node i.val y)
    (fun _ _ ↦ by positivity) (a := ⟨h, hh⟩) (mem_filter.mpr ⟨mem_univ _, hne⟩)
  dsimp only at hs
  linarith

/-- Metric laws and a diameter bound for transport on any route tree. -/
theorem geometry :
    let d := H.leafMetric.dist
    let B := (4 : ℝ)^N
    0 ≤ B ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y ≤ B) := by
  let _ := H.leafMetric
  refine ⟨by positivity, fun _ _ ↦ _root_.dist_nonneg, _root_.dist_self, dist_comm,
    dist_triangle, fun _ _ ↦ dist_eq_zero, fun x y ↦ ?_⟩
  have ht : N - 1 + 1 = N := Nat.sub_add_cancel H.pos
  calc
    H.leafMetric.dist x y ≤ 4 * 4^(N-1) := H.leafMetric_diam (H.node_common ht.ge x y)
    _ = 4^N := by rw [mul_comm, ← pow_succ, ht]

variable [Fintype X] (e : X ≃ Fin (Fintype.card X))

/-- Candidate indices in the prescribed site order. -/
def indices (h : ℕ) (x : X) : Finset (Fin (Fintype.card X)) :=
  univ.filter fun j ↦ H.node h (e.symm j) = H.node h x

theorem mem_indices {h : ℕ} {x y : X} :
    e y ∈ H.indices e h x ↔ H.node h y = H.node h x := by
  simp [indices]

/-- First site in the node, obtained by a finite minimum even at the root. -/
def first (h : ℕ) (x : X) : X :=
  e.symm ((H.indices e h x).min' ⟨e x, (H.mem_indices e).mpr rfl⟩)

/-- Exact search specification for the representative. -/
theorem first_spec (h : ℕ) (x : X) :
    H.node h (H.first e h x) = H.node h x ∧
      ∀ y, H.node h y = H.node h x → e (H.first e h x) ≤ e y := by
  have hn : (H.indices e h x).Nonempty := ⟨e x, (H.mem_indices e).mpr rfl⟩
  refine ⟨(mem_filter.mp ((H.indices e h x).min'_mem hn)).2, ?_⟩
  intro y hy
  rw [first, e.apply_symm_apply]
  exact min'_le _ _ ((H.mem_indices e).mpr hy)

/-- The representative names exactly one occupied node at the given height. -/
theorem first_eq_iff {h : ℕ} {x y : X} :
    H.first e h x = H.first e h y ↔ H.node h x = H.node h y := by
  obtain ⟨hx, mx⟩ := H.first_spec e h x
  obtain ⟨hy, my⟩ := H.first_spec e h y
  constructor
  · intro he
    rw [he, hy] at hx
    exact hx.symm
  · intro he
    exact e.injective (le_antisymm (mx _ (hy.trans he.symm)) (my _ (hx.trans he)))

/-- Ensemble cells and scales on the explicit leaf metric. -/
def levels : @Levels X H.leafMetric :=
  letI := H.leafMetric
  { cell := H.first e
    repr h x := (H.first_eq_iff e).mpr (H.first_spec e h x).1
    zero x := H.leaf_injective (H.first_spec e 0 x).1
    up h x := (H.first_eq_iff e).mpr (H.coarser (Nat.le_succ h) (H.first_spec e h x).1)
    top := N
    root x y := (H.first_eq_iff e).mpr (H.node_common le_rfl x y)
    scale h := 4 * 4^h
    pos h := by positivity
    grow h := by rw [pow_succ, mul_comm ((4 : ℝ)^h)]
    diam _ _ _ he := H.leafMetric_diam ((H.first_eq_iff e).mp he)
    sep _ _ _ hn := H.leafMetric_sep (mt (H.first_eq_iff e).mpr hn) }

/-- Equality of ensemble cells is precisely equality of route nodes. -/
theorem levels_cell_eq_iff {h : ℕ} {x y : X} :
    letI := H.leafMetric
    (H.levels e).cell h x = (H.levels e).cell h y ↔ H.node h x = H.node h y :=
  H.first_eq_iff e

end RouteTree

namespace SampleTree

variable {X S : Type} [Fintype X] {k m n : ℕ} (D : SiteMetric X)

/-- The ensemble metric agrees with the distance used to price the sampled splits. -/
theorem leafMetric_eq [DecidableEq X] (ω : Tape X (n+1)) (x y : X) :
    (H D ω).leafMetric.dist x y = D.treeDist ω x y :=
  leaf_distance D ω x y

/-- The same identity summed over labels, including repeated server sites. -/
theorem cost_eq_treeDist [DecidableEq X] (ω : Tape X (n+1))
    (v : S → X) (x : Fin m → X) (a : Fin m → S) :
    @cost X S m (H D ω).leafMetric v x a = ∑ r, D.treeDist ω (x r) (v (a r)) :=
  sum_congr rfl fun _ _ ↦ leafMetric_eq D ω _ _

variable (hk : 0 < k) (hb : ∀ x y, D.dist x y ≤ k^2) (ω : Tape X (topLevel k + 1))

include hk hb

/-- Pointwise comparison on every tape, with no ambient metric instance. -/
theorem leafMetric_bounds (x y : X) :
    (D.dist x y : ℝ) ≤ 2 * (H D ω).leafMetric.dist x y ∧
      (H D ω).leafMetric.dist x y ≤ 64/3 * (k : ℝ)^2 := by
  rw [leafMetric_eq]
  exact D.normalized_bounds hk ω x y (hb x y)

/-- Metric laws and a uniform diameter for transport on the sites. -/
theorem geometry :
    let d := (H D ω).leafMetric.dist
    let B := 64/3 * (k : ℝ)^2
    0 ≤ B ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y ≤ B) := by
  obtain ⟨_, hn, hr, hs, ht, he, _⟩ := (H D ω).geometry
  exact ⟨by positivity, hn, hr, hs, ht, he, fun x y ↦ (leafMetric_bounds D hk hb ω x y).2⟩

/-- For any labelled assignment the physical cost is at most twice its ensemble cost.
The comparison is deterministic and does not require injectivity of the assignment. -/
theorem cost_le_tree [MetricSpace X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (v : S → X) (x : Fin m → X) (a : Fin m → S) :
    cost v x a ≤ 2 * @cost X S m (H D ω).leafMetric v x a := by
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  rw [hd]
  exact (leafMetric_bounds D hk hb ω (x r) (v (a r))).1

end SampleTree

end OnlineMetricMatching.PathAllocation
