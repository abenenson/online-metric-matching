module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith

/-!
# Weighted derivative bounds

Integration by parts only requires absolute continuity. The bounds apply on
any subinterval, including a degenerate one. Normalization of the weight is
unnecessary. Take b = 1 for the upper interval or a = 0 for the lower one. The crossing and
guide estimates use these inequalities on their winning intervals.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Set
open MeasureTheory (volume)
open intervalIntegral

variable {J f : ℝ → ℝ} {a b B : ℝ}

/-- Integration by parts bounds the weighted derivative error with both endpoint terms. -/
theorem derivative_error (hab : a ≤ b) (hj : AbsolutelyContinuousOnInterval J a b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hn : ∀ x ∈ Icc a b, 0 ≤ J x)
    (hd : ∀ x ∈ Icc a b, |deriv f x| ≤ B * f x) :
    |(∫ x in a..b, deriv J x * f x) - (f b * J b - f a * J a)| ≤
      B * ∫ x in a..b, J x * f x := by
  have he := hj.integral_mul_deriv_eq_deriv_mul hf
  have hi := hf.intervalIntegrable_deriv.continuousOn_mul hj.continuousOn
  have hk := (hj.continuousOn.mul hf.continuousOn).intervalIntegrable
    (μ := volume) |>.const_mul B
  have h₁ : (∫ x in a..b, J x * deriv f x) ≤ B * ∫ x in a..b, J x * f x := by
    rw [← integral_const_mul]
    apply integral_mono_on hab hi hk
    intro x hx
    rw [Pi.mul_apply, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hd x hx)).2 (hn x hx)
  have h₂ : -(∫ x in a..b, J x * deriv f x) ≤ B * ∫ x in a..b, J x * f x := by
    rw [← integral_neg, ← integral_const_mul]
    apply integral_mono_on hab hi.neg hk
    intro x hx
    rw [Pi.mul_apply, Pi.neg_apply, mul_left_comm B, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le).mpr (abs_le.mp (hd x hx)).1) (hn x hx)
  rw [mul_comm (J b), mul_comm (J a)] at he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On an upper interval the lower endpoint contributes a nonpositive term. -/
theorem upper_interval (hab : a ≤ b) (hj : AbsolutelyContinuousOnInterval J a b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hn : ∀ x ∈ Icc a b, 0 ≤ J x)
    (hp : ∀ x ∈ Icc a b, 0 ≤ f x) (hd : ∀ x ∈ Icc a b, |deriv f x| ≤ B * f x) :
    (∫ x in a..b, deriv J x * f x) ≤ (B * ∫ x in a..b, J x * f x) + f b * J b := by
  have ha := left_mem_Icc.mpr hab
  linarith [(abs_le.mp (derivative_error hab hj hf hn hd)).2, mul_nonneg (hp a ha) (hn a ha)]

/-- Reflected estimate on a lower interval. -/
theorem lower_interval (hab : a ≤ b) (hj : AbsolutelyContinuousOnInterval J a b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hn : ∀ x ∈ Icc a b, 0 ≤ J x)
    (hp : ∀ x ∈ Icc a b, 0 ≤ f x) (hd : ∀ x ∈ Icc a b, |deriv f x| ≤ B * f x) :
    (∫ x in a..b, -deriv J x * f x) ≤ (B * ∫ x in a..b, J x * f x) + f a * J a := by
  have hb := right_mem_Icc.mpr hab
  simp only [neg_mul, integral_neg]
  linarith [(abs_le.mp (derivative_error hab hj hf hn hd)).1, mul_nonneg (hp b hb) (hn b hb)]

end OnlineMetricMatching
