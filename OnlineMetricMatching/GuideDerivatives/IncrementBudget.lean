module

public import OnlineMetricMatching.Guides.MeasurableRule

/-!
# Expected increments of the guide

For each fixed history the price increments telescope. Integrating this comparison bounds
the total budget available to the color families by twice the offline cost.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open MeasureTheory Filter Finset

variable {X S Ω : Type} [MetricSpace X] [Fintype X] [Fintype S] [MeasurableSpace Ω]
  {b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {s : S → X}
  {x : Fin b → X} {hb : b ≤ Fintype.card S} {θ : Ω → X → ℝ} {G : Ω → Rule X S}

omit [Fintype X] in
theorem GuideLaw.budget (h : GuideLaw μ s x hb θ G) :
    ∑ i, (∫ ω, inc s x hb θ i ω ∂μ) ≤ 2 * opt s x := by
  unfold inc
  rw [← integral_finsetSum _ (fun i _ ↦ h.integrable i)]
  apply (integral_mono (integrable_finsetSum _ (fun i _ ↦ h.integrable i))
    (integrable_const (2 * opt s x)) (fun ω ↦ sum_progress_le s _ x hb (h.normalized ω))).trans_eq
  simp

end OnlineMetricMatching.Guides
