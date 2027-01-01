module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleContestReindex
public import OnlineMetricMatching.PathAllocation.Lift.SampleLiftData
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParameters

/-!
# Deletion at an occupied cell

The law at each vertex controls its own terminal room. The common row
marginal controls the offers, including the caps used by the row charge.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleContest
open Finset
open scoped Classical
open SampleMenu (O Local Ref lev)
open SampleTree (H depth)
open SampleParameters (Bounds C delta)
open SampleLift (state tree)
open OfferBudget (level level_pos)

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} {n : ℕ} (D : SiteMetric X) (ω : Tape X (n+1))
  (m k : ℕ) (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X) (r : R)
  (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)
  (ref : ∀ i, Ref D ω i)

local notation "G" => H D ω
local notation "V" => RouteTree.Vertex (H D ω)
local notation "Old" => {j // j ≠ r}
local notation "A" => state D ω k (depth k) (fun j : Old ↦ xs (Subtype.val j)) (laws.delete r) S
local notation "B" => state D ω k (depth k) xs laws S
local notation "T" => tree D ω m laws
local notation "T₀" => tree D ω m (laws.delete r)

/-- The menu of the row being inserted, also on the padded slots. -/
def offersAt (e : Fin (n+1) × V) : RowCharge.Offers (Local n k) :=
  (lev D ω k (depth k) (xs r) e.1 hd hb (ref e.1)).offers (laws.μ r) e.2

omit [Nonempty X] in
theorem supply_nn (e : Fin (n+1) × V) (i : Local n k) :
    let a := offersAt D ω k xs laws r hd hb ref e
    0 ≤ 2 * a.weight i * a.prob i := by
  let l := lev D ω k (depth k) (xs r) e.1 hd hb (ref e.1)
  apply mul_nonneg (mul_nonneg (by norm_num) _)
  · rcases i with _ | ⟨a,c⟩
    · exact (l.cross_unit (laws.μ r) e.2).1
    · exact (l.event_unit (laws.μ r) e.2 a).1
  · exact (SampleMenu.local_bounds D ω k (depth k) (xs r) e.1 i).1.1

omit [Nonempty X] [MetricSpace X] in
/-- The numerical code allowance includes the log of the actual mesh
image, even when the dyadic list has repeated entries. -/
private theorem mesh (hk : Bounds k) (v : V) (hv : (G).ht v < n+1) :
    1 + 2 * (3 + Real.log (SampleTree.cellData D ω k (depth k) v hv).radii.card +
      4 * depth k) ≤ C k := by
  apply le_trans _ hk.code
  have h := (SampleParameters.image_log k OfferBudget.dyad).2
  change 1 + 2 * (3 + Real.log ((SampleTree.exponents k).image OfferBudget.dyad).card +
    4 * depth k) ≤ _
  linarith

/-- Code for an actual offer of the fresh row. Its eligibility supplies
one tagged site and one mesh witness for the whole route. -/
theorem fresh_code (hk : Bounds k) (hcard : Fintype.card X ≤ k)
    {g : V → ℝ} (hg : PriceLip (G).dist g)
    {after : V → O R n k → V → V → ℝ} (hnew : LiftPlans (T) (B) after)
    (v : V) (hv : (G).ht v < n+1) (i : Local n k) :
    let a := offersAt D ω k xs laws r hd hb ref (⟨_,hv⟩,v)
    ∃ b, RowCharge.Code (((B).routes v).paid (delta k) g) (after v (r,i))
      b (C k) ((G).len v) (a.budget i) := by
  have he : v ∈ (T).edges := (G).mem_edges.mpr hv
  have hf := (SampleLift.data D ω m k (depth k) xs laws S).fits hg he
  refine RouteTree.routed_code (H := G) (v := v) (J := depth k)
    (P := SampleMenu.treeOffers D ω k (depth k) xs laws.μ) (S := S)
    (x := xs r) (r,i) hk.lift.delta hk.lift.lt_one hf hk.coeff
    (SampleParameters.log_card hcard) (mesh D ω k hk v hv)
    (SampleTree.scales D ω k (depth k) v hv hd) rfl
    (SampleTree.Q_eq D ω k (depth k) v hv) ?_ ?_ (hnew v he)
  · exact fun _ hj _ _ hx hy ↦ SampleTree.node_eq_of_word_eq D ω k (depth k) v hv hj hx hy
  · intro t ht
    obtain ⟨z,u,⟨ht',hz⟩,hw,_⟩ :=
      (SampleMenu.tree_edge D ω k (depth k) xs v hv laws.μ (r,i) t).mp ht
    exact ⟨ht',z,u,hw,hz⟩

/-- At its own height, every nonroot vertex has a contest with the
two exact lift rewards. -/
theorem active
    (hk : Bounds k) (hcard : Fintype.card X ≤ k) (hm : ∑ x, cap x ≤ m)
    {g : V → ℝ} (hg : PriceLip (G).dist g)
    {after : V → O R n k → V → V → ℝ} {before : V → O Old n k → V → V → ℝ}
    (hnew : LiftPlans (T) (B) after) (hold : LiftBest (T₀) (A) (delta k) g before)
    (v : V) (hv : (G).ht v < n+1) :
    ∃ z : RowCharge.Contest (O Old n k) (Local n k) V V (V ⊕ X) (delta k) (C k)
        ((G).len v) (offersAt D ω k xs laws r hd hb ref (⟨_,hv⟩,v)),
      z.oldValue = ((A).routes v).reward (delta k) g (before v) ∧
      z.newValue = ((B).routes v).reward (delta k) g (after v) := by
  have he : v ∈ (T).edges := (G).mem_edges.mpr hv
  refine assemble ((A).routes v) ((B).routes v) (insertRow r)
    (hnew v he) (hold v he)
    (laws.delete_room (SampleLift.base D ω m) hm (G).root_cell r)
    rfl rfl ?_ ?_ ?_
  · intro o
    exact (SampleLift.delete_state D ω k (depth k) xs laws S r v o).2.2.2.2.2
  · intro i
    exact ⟨SampleMenu.tree_weight D ω k (depth k) xs v hv laws.μ (r,i),
      SampleMenu.level_cap D ω k (depth k) xs v hv hd hb laws.μ (ref ⟨_,hv⟩) (r,i)⟩
  · exact fun i _ ↦ fresh_code D ω m k xs laws S r hd hb ref hk hcard hg hnew v hv i

end OnlineMetricMatching.PathAllocation.SampleContest
