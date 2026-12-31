module

public import OnlineMetricMatching.Prices.WeightedDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp

/-!
# The private price density

The decreasing exponential is normalized on the unit interval. Its upper
endpoint mass compensates for the number of descendants at a given depth. The product law uses
this normalization on each price axis.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Real Set MeasureTheory Filter

def rate (N : ℕ) := 1 + log N

theorem rate_pos {N : ℕ} (h : 1 ≤ N) : 0 < rate N :=
  add_pos_of_pos_of_nonneg one_pos (log_nonneg (by exact_mod_cast h))

def density (B z : ℝ) := B / (exp B - 1) * exp (B - B * z)

variable {B : ℝ}

theorem density_positive (hb : 0 < B) (z : ℝ) : 0 < density B z :=
  mul_pos (div_pos hb (sub_pos.mpr (one_lt_exp_iff.mpr hb))) (exp_pos _)

theorem density_deriv (B z : ℝ) : HasDerivAt (density B) (-B * density B z) z := by
  have h := (((((hasDerivAt_id' z).const_mul B).const_sub B).exp).const_mul
    (B / (exp B - 1)))
  exact h.congr_deriv (by unfold density; ring)

theorem density_smooth (B : ℝ) : ContDiff ℝ 1 (density B) := by
  unfold density
  fun_prop

theorem normalized (hb : 0 < B) : ∫ z in (0 : ℝ)..1, density B z = 1 := by
  have h (z : ℝ) : HasDerivAt (fun t ↦ density B t / (-B)) (density B z) z :=
    ((density_deriv B z).div_const (-B)).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ h z)
    ((density_smooth B).continuous.intervalIntegrable _ _)]
  have ht := sub_pos.mpr (one_lt_exp_iff.mpr hb)
  simp only [density, mul_one, sub_self, exp_zero, mul_zero, sub_zero]
  field_simp
  ring

theorem endpoint {N : ℕ} (h : 1 ≤ N) :
    N * density (rate N) 1 ≤ rate N / (exp 1 - 1) := by
  have hp := rate_pos h
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h
  have he : exp (rate N) = exp 1 * N := by
    rw [rate, exp_add, exp_log (by linarith : (0 : ℝ) < N)]
  rw [density, mul_one, sub_self, exp_zero, mul_one, ← mul_div_assoc]
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hp))
    (sub_pos.mpr (one_lt_exp_iff.mpr one_pos)), he]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hn)]

/-- The actual probability measure used for a coordinate. -/
def coin (B : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun z ↦ ENNReal.ofReal (density B z))

theorem coin_probability (hb : 0 < B) : IsProbabilityMeasure (coin B) := by
  constructor
  rw [coin, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((density_smooth B).continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun z ↦ (density_positive hb z).le),
    ← intervalIntegral.integral_of_le zero_le_one, normalized hb, ENNReal.ofReal_one]

theorem coin_integral (hb : 0 < B) (g : ℝ → ℝ) :
    ∫ z, g z ∂coin B = ∫ z in (0 : ℝ)..1, g z * density B z := by
  rw [coin, integral_withDensity_eq_integral_toReal_smul
    ((density_smooth B).continuous.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g, intervalIntegral.integral_of_le zero_le_one]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (density_positive hb _).le, mul_comm]

theorem coin_bound (hb : 0 < B) {J g : ℝ → ℝ}
    (hj : AbsolutelyContinuousOnInterval J 0 1) (hn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ J z)
    (hg : ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 → deriv J z = g z) :
    ∫ z, g z ∂coin B ≤ B * (∫ z, J z ∂coin B) + density B 1 * J 1 := by
  rw [coin_integral hb, coin_integral hb]
  apply le_trans (b := ∫ z in (0 : ℝ)..1, deriv J z * density B z)
  · apply le_of_eq
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg] with z hz h
    rw [uIoc_of_le zero_le_one] at h
    rw [hz (Ioc_subset_Icc_self h)]
  apply upper_interval zero_le_one hj
    (density_smooth B).contDiffOn.absolutelyContinuousOnInterval hn
    (fun z _ ↦ (density_positive hb z).le)
  intro z _
  rw [(density_deriv B z).deriv, abs_mul, abs_neg, abs_of_pos hb, abs_of_pos (density_positive hb _)]

end OnlineMetricMatching.Tree
