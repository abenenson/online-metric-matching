module

public import OnlineMetricMatching.Model
public import OnlineMetricMatching.Redirection.DistanceTransfer
public import OnlineMetricMatching.GuideCosts.ExpectedDistance
public import OnlineMetricMatching.GuideDerivatives.JointRecommendations

/-!
# Online metric matching

The shared threshold and the joint guide lottery give the two estimates
used by redirection. After the distance reduction the same algorithm
achieves power eleven on the iterated logarithm.
-/

public section
namespace OnlineMetricMatching
open SegmentGuides

/-- The two estimates used in redirection are stated in `GuideCosts/SegmentCharges.lean`.
`SegmentGuides.GuideDistanceBound` bounds the sum of auxiliary distances for each pair of sites.
`SegmentGuides.GuideBudgetBound` controls the joint lottery of recommendations on every prefix. -/
theorem guide_estimates (k : ℕ) :
    ∃ C E, SegmentGuides.Online.GuideEstimates k C E := by
  refine ⟨derivativeLoss k, distanceLoss k, ?_, ?_, ?_, ?_⟩
  · unfold SegmentGuides.Online.quadratic derivativeLoss
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)⟩
  · unfold SegmentGuides.Online.quadratic distanceLoss
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)⟩
  · intro X _ _ hk P B hP hB
    exact sum_guideDist_le hk hP hB
  · intro X S _ _ _ hk u σ N hn v
    exact separation_and_stop hk hn v

/-- For each placement, one online algorithm serves every feasible request history. -/
theorem matchingBound_4_3 : MatchingBound (4/3) :=
  SegmentGuides.Online.finish guide_estimates

/-- The direct estimate with power eleven on the iterated logarithm. -/
theorem matchingBound_4_3_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] [Finite X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        Competitive v p (C * (10 + Real.log k) ^ (4/3 : ℝ) *
          (1 + Real.log (10 + Real.log k)) ^ 11) :=
  SegmentGuides.Online.explicit_bound guide_estimates

end OnlineMetricMatching
