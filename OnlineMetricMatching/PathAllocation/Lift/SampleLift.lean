module

public import OnlineMetricMatching.PathAllocation.Lift.SampleLiftCoverage

/-! Price extension and shrinking support in the sampled game. -/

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

variable {β δ ρ : ℝ}

section
variable {V N U I : Type} [Fintype V] [Fintype N] [Fintype U] [Fintype I]
  {T : LiftTree V N} {A : LiftState V U I} {f : V → ℝ} {z y : V → U → V → V → ℝ}
  {J : ℕ}

/-- Reoptimizing independently at fixed prices only increases the value. -/
theorem le_best (p : LiftBudget β δ ρ J) (hz : LiftPlans T A z) (hy : LiftBest T A δ f y) :
    liftValue T A β δ ρ f z ≤ liftValue T A β δ ρ f y := by
  refine add_le_add le_rfl (sum_le_sum fun v hv ↦ add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left ((hy v hv).2 (hz v hv))
    (mul_nonneg (mul_nonneg (by norm_num) p.beta.le) (pow_nonneg p.rho.le _))
end

variable {f : (H D ω).Vertex → ℝ}
  {z : (H D ω).Vertex → O R n k → (H D ω).Vertex → (H D ω).Vertex → ℝ}

theorem zero_plans : LiftPlans (tree D ω m laws) (state D ω k J xs laws S) 0 := by
  intro v hv
  have h : (H D ω).ht v < n+1 := (H D ω).mem_edges.mp hv
  have hc (o : O R n k) : 0 ≤ ((state D ω k J xs laws S).routes v).cap o :=
    (laws.supply_nn (SampleMenu.offers D ω k J xs v h) o).trans
      (SampleMenu.supply_eq D ω k J xs v h laws.μ o).symm.le
  have hq : ∀ t, 0 ≤ (tree D ω m laws).mean t := laws.mean_nonneg (base D ω m)
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, ?_⟩
  constructor <;> simp [collapse, hc, hq]

theorem best (δ : ℝ) (f : (H D ω).Vertex → ℝ) :
    ∃ y, LiftBest (tree D ω m laws) (state D ω k J xs laws S) δ f y :=
  laws.reoptimize (base D ω m) _ (zero_plans D ω m k J xs laws S) δ f

/-- At fixed price, the comparison also works with any specified maximizer
on the original support. -/
theorem shrink_le {S S' : Finset X} (hs : S' ⊆ S) (p : LiftBudget β δ ρ J)
    (hf : PriceLip (H D ω).dist f)
    (hz : LiftPlans (tree D ω m laws) (state D ω k J xs laws S') z)
    {y} (hy : LiftBest (tree D ω m laws) (state D ω k J xs laws S) δ f y) :
    liftValue (tree D ω m laws) (state D ω k J xs laws S') β δ ρ f z ≤
    liftValue (tree D ω m laws) (state D ω k J xs laws S) β δ ρ f y :=
  lift_shrink (data D ω m k J xs laws S) p hf (restriction D ω m k J xs laws hs) hy hz

/-- The actual smaller support has more lost ancestors. Every small-support
plan is bounded by one common optimizer for the larger support. -/
theorem shrink {S S' : Finset X} (hs : S' ⊆ S) (p : LiftBudget β δ ρ J)
    (hf : PriceLip (H D ω).dist f) :
    let T := tree D ω m laws
    let A := state D ω k J xs laws S
    let B := state D ω k J xs laws S'
    A.count ≤ B.count ∧ ∃ y, LiftBest T A δ f y ∧
      ∀ z, LiftPlans T B z → liftValue T B β δ ρ f z ≤ liftValue T A β δ ρ f y := by
  obtain ⟨y,hy⟩ := best D ω m k J xs laws S δ f
  exact ⟨count_mono D ω k J xs laws hs, y, hy, fun _ hz ↦
    shrink_le D ω m k J xs laws hs p hf hz hy⟩

omit [Fintype X] [Nonempty X] [MetricSpace X] in
theorem live {C : Type} {N : ℕ} (G : RouteTree X C N) {S : Finset X}
    (h : S.Nonempty) : (G.support S).Nonempty := h.image _

omit [Nonempty X] in
/-- Deletion uses the original row table restricted to surviving indices. -/
theorem delete_eq (r : R) :
    state D ω k J (fun j : {j // j ≠ r} ↦ xs j.val) (laws.delete r) S =
      (H D ω).state J (SampleMenu.treeOffers D ω k J
        (fun j : {j // j ≠ r} ↦ xs j.val) (fun j ↦ laws.μ j.val)) S := rfl

section Normalized

variable (w : Tape X (topLevel k+1)) (L : SeparateLaws cap (H D w).cell R)
  {g : (H D w).Vertex → ℝ}
  {u : (H D w).Vertex → O R (topLevel k) k → (H D w).Vertex → (H D w).Vertex → ℝ}

/-- Extension from the available leaves for an arbitrary feasible plan.
Both optimizations are over the sampled menus. -/
theorem largest (hm : ∑ x, cap x ≤ m) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10)
    (hs : S.Nonempty) (p : LiftBudget β δ ρ J) (hg : PriceLip (H D w).dist g)
    (hu : LiftPlans (tree D w m L) (state D w k J xs L S) u) :
    let T := tree D w m L
    let A := state D w k J xs L S
    let F := largestExtension (H D w).dist g ((H D w).support S) (live (H D w) hs)
    PriceLip (H D w).dist F ∧ g ≤ F ∧ (∀ v ∈ A.S, F v = g v) ∧
    ∃ y, LiftBest T A δ F y ∧ liftValue T A β δ ρ g u ≤ liftValue T A β δ ρ F y +
      SeparateLaws.liftFactor (H D w).Vertex (O R (topLevel k) k) (64/3 * (k : ℝ)^2) *
        L.E (base D w m) := by
  have cover := perturbed D w m k J xs L S hm hd hb hk hr
  obtain ⟨z,hz⟩ := L.reoptimize (base D w m) _ hu δ g
  have hp : 0 < k := Fintype.card_pos.trans_le hk
  obtain ⟨hF,le,eq,y,hy,h⟩ := cover.largest (trim _ _) hm (H D w).root_cell
    (partitions D w m) (data D w m k J xs L S) p (diameter D hp w)
    (live (H D w) hs) hg hz
  exact ⟨hF,le,eq,y,hy,(le_best p hu hz).trans h⟩

/-- Pairing cancels any common shift after extension, including normalization
at the root. The optimizer is chosen before the shift. -/
theorem largest_pair (hm : ∑ x, cap x ≤ m) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10)
    (hs : S.Nonempty) (p : LiftBudget β δ ρ J) (hg : PriceLip (H D w).dist g)
    (hu : LiftPlans (tree D w m L) (state D w k J xs L S) u) :
    let T := tree D w m L
    let A := state D w k J xs L S
    let F := largestExtension (H D w).dist g ((H D w).support S) (live (H D w) hs)
    ∃ y, LiftBest T A δ F y ∧ ∀ (r : (H D w).Vertex → ℝ) (c : ℝ),
      (∑ v ∈ A.S, r v) = T.mass →
      liftValue T A β δ ρ g u - ∑ v ∈ A.S, r v * g v ≤
        (liftValue T A β δ ρ (fun v ↦ F v + c) y - ∑ v ∈ A.S, r v * (F v + c)) +
        SeparateLaws.liftFactor (H D w).Vertex (O R (topLevel k) k) (64/3 * (k : ℝ)^2) *
          L.E (base D w m) := by
  intro T A F
  obtain ⟨_,_,eq,y,hy,h⟩ := largest D m k J xs S w L hm hd hb hk hr hs p hg hu
  refine ⟨y,hy,fun r c mass ↦ ?_⟩
  have pair : ∑ v ∈ A.S, r v * F v = ∑ v ∈ A.S, r v * g v :=
    sum_congr rfl fun v hv ↦ congrArg (r v * ·) (eq v hv)
  rw [liftValue_pair_shift T A β δ ρ F y c r mass, pair, sub_add_eq_add_sub]
  exact sub_le_sub h le_rfl

end Normalized

end OnlineMetricMatching.PathAllocation.SampleLift
