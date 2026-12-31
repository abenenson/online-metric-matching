module

public import OnlineMetricMatching.RunningTime.Guarantee
public import OnlineMetricMatching.Prices.ExponentialDensity
public import OnlineMetricMatching.Prices.NodePrices
public import OnlineMetricMatching.GrowthAndCuts.ThresholdChanges

/-!
# Sampling the decreasing density from a uniform real

The inverse uses a single uniform draw, including both endpoints. Clamping
makes the input to the logarithm positive on every tape. Equality of all
lower interval masses identifies the pushforward with the price measure.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open MeasureTheory Real Set
open Tree.Plan (clamp)
open scoped Classical

lemma uniform_eq : uniform = Scales.uniform := by
  unfold uniform Scales.uniform
  rw [restrict_Ioc_eq_restrict_Icc]

def uniformToCoin (b u : ℝ) := -log (1 - clamp u * (1 - exp (-b))) / b
def coinCDF (b t : ℝ) := (1 - exp (-(b*t))) / (1 - exp (-b))

variable {b t : ℝ}

lemma draw_arg_pos (hb : 0 < b) (u : ℝ) : 0 < 1 - clamp u * (1 - exp (-b)) := by
  have h : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hc : clamp u ≤ 1 := max_le zero_le_one (min_le_left ..)
  linarith [mul_le_of_le_one_left h.le hc,exp_pos (-b)]

lemma uniformToCoin_le (hb : 0 < b) (u t : ℝ) :
    uniformToCoin b u ≤ t ↔ clamp u ≤ coinCDF b t := by
  have h : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [uniformToCoin,div_le_iff₀ hb,neg_le,← exp_le_exp,exp_log (draw_arg_pos hb u),
    coinCDF,le_div_iff₀ h,mul_comm t b]
  constructor <;> intro <;> linarith

lemma coinCDF_mem (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) : coinCDF b t ∈ Icc (0:ℝ) 1 := by
  have h : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold coinCDF
  exact ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [ht.1]))) h.le,
    (div_le_iff₀ h).mpr (by
      rw [one_mul]
      exact sub_le_sub_left (exp_le_exp.mpr (by nlinarith [ht.2])) _)⟩

lemma uniformToCoin_mem (hb : 0 < b) (u : ℝ) : uniformToCoin b u ∈ Icc (0:ℝ) 1 := by
  have h : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hc : 0 ≤ clamp u := le_max_left ..
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos (draw_arg_pos hb u).le
    (sub_le_self _ (mul_nonneg hc h.le)))) hb.le,?_⟩
  rw [uniformToCoin_le hb,coinCDF,mul_one,div_self h.ne']
  exact max_le zero_le_one (min_le_left ..)

lemma coin_mass (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    Tree.coin b (Iic t) = ENNReal.ofReal (coinCDF b t) := by
  rw [Tree.coin,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le ht.2,← ofReal_integral_eq_lintegral_ofReal
      ((Tree.density_smooth b).continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun z ↦ (Tree.density_positive hb z).le),
    ← intervalIntegral.integral_of_le ht.1]
  have h (z : ℝ) : HasDerivAt (fun v ↦ Tree.density b v / (-b)) (Tree.density b z) z := by
    exact (((Tree.density_deriv b z).div_const (-b)).congr_deriv (by field_simp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ h z)
    ((Tree.density_smooth b).continuous.intervalIntegrable _ _)]
  congr 1
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hb)
  have hh := exp_pos b
  rw [Tree.density,Tree.density,coinCDF,mul_zero,sub_zero,exp_sub,exp_neg,exp_neg]
  field_simp
  ring

theorem uniformToCoin_law (hb : 0 < b) :
    MeasurePreserving (uniformToCoin b) uniform (Tree.coin b) := by
  have hm : Measurable (uniformToCoin b) := by unfold uniformToCoin clamp; fun_prop
  refine ⟨hm,?_⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic]
  by_cases h0 : t < 0
  · have he : uniformToCoin b ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ h0.not_ge ((uniformToCoin_mem hb u).1.trans hu)
    rw [he,measure_empty,Tree.coin,withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioc_of_le (by linarith : t ≤ 1),
      Ioc_eq_empty_of_le h0.le]
    simp
  by_cases h1 : 1 < t
  · have he : uniformToCoin b ⁻¹' Iic t = univ :=
      eq_univ_of_forall fun u ↦ (uniformToCoin_mem hb u).2.trans h1.le
    have hs : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 1 :=
      inter_eq_self_of_subset_right fun _ hu ↦ hu.2.trans h1.le
    rw [he,measure_univ,← @measure_univ _ _ (Tree.coin b) (Tree.coin_probability hb),
      Tree.coin,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Iic,
      Measure.restrict_univ,Measure.restrict_restrict measurableSet_Iic,hs]
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt h0,le_of_not_gt h1⟩
  have he : uniformToCoin b ⁻¹' Iic t ∩ Icc 0 1 = Icc 0 (coinCDF b t) := by
    ext u
    simp only [mem_inter_iff,mem_preimage,mem_Iic,uniformToCoin_le hb]
    exact ⟨fun ⟨h,hu⟩ ↦ ⟨hu.1,(Tree.Plan.clamp_eq hu).ge.trans h⟩,fun h ↦
      have hu : u ∈ Icc (0:ℝ) 1 := ⟨h.1,h.2.trans (coinCDF_mem hb ht).2⟩
      ⟨(Tree.Plan.clamp_eq hu).le.trans h.2,hu⟩⟩
  rw [uniform,Measure.restrict_apply (measurableSet_Iic.preimage hm),he,volume_Icc,
    sub_zero,coin_mass hb ht]

end OnlineMetricMatching.RunningTime
