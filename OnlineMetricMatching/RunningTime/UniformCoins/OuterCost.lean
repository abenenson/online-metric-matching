module

public import OnlineMetricMatching.RunningTime.UniformCoins.UniformOffset
public import OnlineMetricMatching.RunningTime.UniformCoins.ThresholdCharge

/-!
# Two outer draws and the offline comparator

The same injection of requests into server copies works in all guide
metrics. Resampling the offset, summing the pairwise envelopes and
integrating the threshold gives the normalized-space cost multiplier.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open Online
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k n t : ℕ}
  {B : Family k X}

def resample (a : Set (Fin t)) (f : Tape t → ℝ) (ω : Tape t) :=
  ∫ z, f (splice a ω z) ∂tapeLaw t

lemma resample_integrable (a : Set (Fin t)) {f : Tape t → ℝ} (hf : Integrable f (tapeLaw t)) :
    Integrable (resample a f) (tapeLaw t) := by
  have hm := splice_law a
  have hp := (show Integrable _ _ from hm.map_eq.symm ▸ hf).comp_measurable hm.measurable
  exact hp.integral_prod_left

lemma resample_nn (a : Set (Fin t)) {f : Tape t → ℝ} (hf : ∀ ω, 0 ≤ f ω) (ω : Tape t) :
    0 ≤ resample a f ω := integral_nonneg fun _ ↦ hf _

def factor (k : ℕ) := auxiliaryFactor k (derivativeLoss k)

lemma factor_nn (k : ℕ) : 0 ≤ factor k := aux_nn k (by unfold derivativeLoss; positivity)

def normalizedRatio (k : ℕ) := factor k * distanceLoss k * m k * K k

def comparison (B : Family k X) (v : S → X) (s : Fin n → X) (u : ℝ) (σ : Offset k) :=
  factor k * ∑ r ∈ guides k, Guides.guideOpt (guideDist k u σ (B u σ) r) v s

variable (hk : Space k X) (hn : ∀ u σ, Valid k u σ (B u σ)) (v : S → X)
  (s : Fin n → X) (h : n ≤ Fintype.card S)

include hk hn in
lemma compare_offset (u : ℝ) (a : Fin n → S) (ha : Injective a) :
    offsetMean k (comparison B v s u) ≤ factor k * ∑ i, allowance k u (s i) (v (a i)) := by
  rw [← offset_expectation]
  unfold comparison
  rw [Lottery.mul]
  apply mul_le_mul_of_nonneg_left _ (factor_nn k)
  apply le_trans (b := (offsets k).mean fun σ ↦ ∑ i, ∑ r ∈ guides k,
    guideDist k u σ (B u σ) r (s i) (v (a i)))
  · apply Lottery.mono
    intro σ
    rw [sum_comm (s := univ)]
    exact sum_le_sum fun r _ ↦ csInf_le (Set.toFinite _).bddBelow ⟨a,ha,rfl⟩
  rw [Online.mean_sum]
  apply sum_le_sum
  intro i _
  rw [offset_expectation]
  exact Spatial.distance_sum hk (B := B) u (hn u) _ _

include hk hn h in
theorem outer_cost (i j : Fin t) (hne : i ≠ j) (f : Tape t → ℝ)
    (hf : Integrable f (tapeLaw t)) (h₀ : ∀ ω, 0 ≤ f ω)
    (hb : ∀ ω, f ω ≤ comparison B v s (clamp (ω i)) (offset k (clamp (ω j)))) :
    (∫ ω, f ω ∂tapeLaw t) ≤ normalizedRatio k * opt v s := by
  obtain ⟨a,ha,he,_⟩ := exists_optimal v s h
  let g := fun (l : Fin n) (ω : Tape t) ↦ allowance k (clamp (ω i)) (s l) (v (a l))
  have hi (l) : Integrable (g l) (tapeLaw t) := allowance_integrable i _ _
  have hc (ω : Tape t) : resample {j} f ω ≤ factor k * ∑ l, g l ω := by
    apply le_trans _ (compare_offset hk hn v s (clamp (ω i)) a ha)
    rw [← offset_mean j]
    let c := fun (z : Tape t) (r : Offset k) ↦
      if clamp (z j) * m k ≤ (r.val : ℝ) + 1 then true else false
    have hm : Measurable c := by
      apply Measurable.of_eval
      intro r
      exact Measurable.ite (measurableSet_le ((threshold_law j).measurable.mul_const _)
        measurable_const) measurable_const measurable_const
    have hr (z w : Tape t) (he : c z = c w) :
        offset k (clamp (z j)) = offset k (clamp (w j)) := by
      have hd : eligible k (clamp (z j)) = eligible k (clamp (w j)) := by
        exact filter_congr fun r _ ↦ by simpa [c] using congrFun he r
      simp only [offset,hd]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ h₀ _)
      (finite_observable _ hm (fun z w e ↦ congrArg _ (hr z w e)))
    exact Eventually.of_forall fun z ↦ by
      simpa [splice,hne] using hb (splice {j} ω z)
  rw [integrate_splice {j} hf]
  have hi' := integrable_finsetSum univ (fun l _ ↦ hi l)
  apply (integral_mono (resample_integrable {j} hf) (hi'.const_mul (factor k)) hc).trans
  rw [integral_const_mul,integral_finsetSum _ (fun l _ ↦ hi l),← he]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun l _ ↦
    allowance_mean hk i (s l) (v (a l))) (factor_nn k)).trans
  rw [← mul_sum,cost,normalizedRatio]
  exact le_of_eq (by ring)

end OnlineMetricMatching.RunningTime
