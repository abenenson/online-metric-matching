module

public import OnlineMetricMatching.GuideDerivatives.CommonLottery
public import OnlineMetricMatching.GuideDerivatives.PriceLines

/-!
# The guide budget and the signed stop

The product measure includes the coins for every guide. The face bound
therefore yields one budget on the same joint sample for each prefix.
The stop and correction coins have fixed slopes, so their signed costs
pass to the finite lottery using just the guide action. The deterministic payment
in `Redirection/StopPayment.lean` uses this signed estimate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}

variable {x y : X}

namespace Competition
variable {t : ↥(guides k)}

variable {S : Type} [Fintype S] {n : ℕ}

variable (hk : Space k X) (hn : Valid k u σ N) (v : S → X) (t : ↥(guides k))
  (xs : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)


def step :=
  let f := θ u σ N t
  letI := Auxiliary.metric hk hn t
  Integration.budget v xs h f (μ k N) (Integration.endpoint rates) i

lemma step_bounds :
    (∑ i, step hk hn v t xs h i) ≤ 4 * Guides.guideOpt (guideDist k u σ N t) v xs ∧
    ∀ i, 0 ≤ step hk hn v t xs h i := by
  have hm := θ_meas u σ N t
  have hl := θ_lip hk hn t
  have hf := face_bound hk.positive N (private_card hk.positive)
  let _ : IsProbabilityMeasure (μ k N) := Integration.probability rates_ge
  let _ := Auxiliary.metric hk hn t
  have hg := Guides.Prefix.law v xs h hm (μ k N) hl
  exact ⟨Integration.total hg hm (Integration.endpoint_nn rates_ge) hf,
    Integration.budget_nn hg (Integration.endpoint_nn rates_ge)⟩

variable {P : Lottery (Sample k N)}

lemma private_bound (hP : Sampled hk hn v P) (d : Private k) (f : X → ℝ)
    (he : ∀ (ω : Sample k N) x, ∃ b, ∀ z, θ u σ N t (update ω (.inr d) z) x =
      b + f x * clamp z) :
    P.mean (fun ω ↦ f (recommendation hk hn v t xs h i ω) - f (xs i)) ≤
      rate k 1 * step hk hn v t xs h i := by
  rw [hP _ (by
    intro ω ω' ha
    unfold recommendation
    rw [ha.run t xs h])]
  have hm := θ_meas u σ N t
  have hl := θ_lip hk hn t
  let _ := Auxiliary.metric hk hn t
  exact Integration.fixed v xs h rates_ge hm hl i (.inr d) f he

lemma signed_stop (hP : Sampled hk hn v P) :
    P.mean (fun ω ↦ Z k u σ t (recommendation hk hn v t xs h i ω) - Z k u σ t (xs i)) ≤
      rate k 1 * step hk hn v t xs h i :=
  private_bound hk hn v t xs h i hP (t,none) (Z k u σ t) (stop_line u σ t)

def correction (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (j : ℕ) (x : X) :=
  R j * Phi k (p k u σ t j x)

lemma correction_bound (hP : Sampled hk hn v P) (hj : j ∈ Scales.levels k) :
    P.mean (fun ω ↦ correction u σ t j (recommendation hk hn v t xs h i ω) -
      correction u σ t j (xs i)) ≤ rate k 1 * step hk hn v t xs h i :=
  private_bound hk hn v t xs h i hP (t,some ⟨j,hj⟩) (correction u σ t j)
    (tilt_line u σ t hj)

end Competition

end OnlineMetricMatching.SegmentGuides
