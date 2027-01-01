module

public import OnlineMetricMatching.PathAllocation.Lift.SampleLiftData
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.MatrixRepairFlow

/-! Local sampled comparators and repair at the caps of the actual game. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleLift
open Finset
open scoped Classical
open SampleTree (H)
open SampleMenu (O)

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} {n : ℕ} (D : SiteMetric X) (ω : Tape X (n+1))
  (m k J : ℕ) (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X)

theorem trim (U V : Type) [Fintype U] [Fintype V] : SeparateLaws.Trim U V := by
  intro edge s s' q q' x h hs hq
  exact h.trim hs hq

/-- The precise pre-trim witness, using the offer table of the cell's own rows. -/
theorem local_coverage (hm : ∑ x, cap x ≤ m) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10)
    (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1) :
    let P := SampleMenu.treeOffersBy D ω k J xs (fun w ↦ SampleMenu.localRows (laws.law w))
    (∃ y, CoverageFeasible ((state D ω k J xs laws S).routes v).edge (P.cap v)
      (fun t ↦ (laws.single v).roomFor ((H D ω).cell t)) y ∧
      (tree D ω m laws).variation v ≤ allocated y) ∧
    ∀ o, |P.cap v o - ((state D ω k J xs laws S).routes v).cap o| ≤
      2 * laws.E (base D ω m) := by
  intro P
  let F := SampleMenu.offers D ω k J xs v hv
  have edge : ((state D ω k J xs laws S).routes v).edge = F.ok :=
    funext fun o ↦ funext fun t ↦ propext (SampleMenu.tree_edge D ω k J xs v hv laws.μ o t)
  have localEq : P.cap v = (laws.single v).supply F :=
    funext (SampleMenu.local_supply D ω k J xs v hv laws.law)
  rw [edge, localEq]
  constructor
  · exact laws.local_coverage (base D ω m) hm v (SampleTree.cellData D ω k J v hv)
      (SampleMenu.tag D ω J v) xs F rfl (fun _ _ h ↦ h.2)
      (SampleMenu.menu D ω k J xs v hv hd hb) (SampleTree.mesh D ω k J v hv hd hb hk hr)
  intro o
  have capEq : ((state D ω k J xs laws S).routes v).cap o = laws.supply F o :=
    SampleMenu.supply_eq D ω k J xs v hv laws.μ o
  rw [capEq]
  exact laws.supply_error (base D ω m) ((H D ω).mem_edges.mpr hv) F o
    (SampleMenu.local_bounds D ω k J (xs o.1) ⟨_,hv⟩ o.2).1.2

/-- The root index is unused by the comparator. A leaf supplies a default
for extending the edge-indexed menus to the entire vertex type. -/
theorem perturbed (hm : ∑ x, cap x ≤ m) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10) :
    laws.Perturbed (base D ω m) (state D ω k J xs laws S) := by
  let G := H D ω
  let e (v : G.Vertex) : {u // G.ht u < n+1} :=
    if h : G.ht v < n+1 then ⟨v,h⟩ else ⟨G.leaf (G.site v), by simp⟩
  have he (v : G.Vertex) (hv : v ∈ (base D ω m).edges) :
      e v = ⟨v,G.mem_edges.mp hv⟩ := dite_eq_left (G.mem_edges.mp hv)
  apply laws.perturbed (base D ω m) hm G.root_cell (state D ω k J xs laws S)
    (fun v ↦ SampleTree.cellData D ω k J (e v).1 (e v).2)
    (SampleMenu.tag D ω J) xs (fun v ↦ SampleMenu.offers D ω k J xs (e v).1 (e v).2)
    ((k : ℝ)^2)
  · intro v hv
    rw [he v hv]
    rfl
  · exact fun _ _ _ _ h ↦ h.2
  · intro v hv
    rw [he v hv]
    exact SampleMenu.menu D ω k J xs v _ hd hb
  · exact fun v _ ↦ SampleTree.mesh D ω k J (e v).1 (e v).2 hd hb hk hr
  · exact fun v _ o ↦ (SampleMenu.local_bounds D ω k J (xs o.1) ⟨_,(e v).2⟩ o.2).1.2
  · intro v hv o t
    rw [he v hv]
    exact (SampleMenu.tree_edge D ω k J xs v (G.mem_edges.mp hv) laws.μ o t).mpr
  · intro v hv o
    rw [he v hv]
    exact (SampleMenu.supply_eq D ω k J xs v (G.mem_edges.mp hv) laws.μ o).symm.le

theorem trimmed (hm : ∑ x, cap x ≤ m) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10)
    (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1) :
    let T := tree D ω m laws
    let A := (state D ω k J xs laws S).routes v
    ∃ y, Feasible A.edge A.cap T.mean y ∧ T.variation v -
      2 * laws.allowance (base D ω m) (O R n k) ≤ allocated y := by
  apply (perturbed D ω m k J xs laws S hm hd hb hk hr).trimmed (trim _ _)
    ((H D ω).mem_edges.mpr hv)
  intro o
  exact (laws.supply_nn (SampleMenu.offers D ω k J xs v hv) o).trans
    (SampleMenu.supply_eq D ω k J xs v hv laws.μ o).symm.le

end OnlineMetricMatching.PathAllocation.SampleLift
