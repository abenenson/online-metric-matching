module

public import OnlineMetricMatching.GrowthAndCuts.SharedThreshold
public import OnlineMetricMatching.Prices.ExponentialDensity

/-!
# Endpoint density of a color family

The factor of twice the logarithm of the family size compensates for
summing all its upper faces. The same estimate includes a singleton.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open scoped Classical


namespace Integration
open Real

variable {k : ℕ}

theorem rate_ge (N : ℕ) : 1 ≤ rate k N := by
  have hk : 10 ≤ K k := le_add_of_nonneg_right (Nat.cast_nonneg _)
  unfold rate
  have h := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ K k)
  linarith [log_two_gt_d9,log_natCast_nonneg N]

theorem rate_end (N : ℕ) :
    N * Tree.density (rate k N) 1 ≤ (K k ^ 90)⁻¹ := by
  have hk : 10 ≤ K k := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hp : 0 < K k := by linarith
  rcases Nat.eq_zero_or_pos N with h|h
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have hn' : 0 < (N:ℝ) := by linarith
  have he : exp (rate k N) = K k ^100 * (N:ℝ)^2 := by
    rw [rate,exp_add,two_mul,exp_add,exp_log hn',sq]
    rw [show (100:ℝ) = (↑(100:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log hp]
  have ht : rate k N ≤ 102 * K k * N := by
    unfold rate
    nlinarith [log_le_sub_one_of_pos hp, log_le_sub_one_of_pos hn']
  have hb : 204 * K k ≤ K k ^10 := by
    have hh := pow_le_pow_left₀ (by norm_num) hk 9
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  have hu := mul_le_mul_of_nonneg_right ht hn'.le
  have hv : N * rate k N ≤ K k ^ 10 * (N:ℝ)^2 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (N:ℝ))]
  have hr := rate_ge (k := k) N
  have hh := add_one_le_exp (rate k N)
  rw [Tree.density,mul_one,sub_self,exp_zero,mul_one,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (by linarith : 0 < exp (rate k N)-1) (by positivity)]
  have hh' := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ K k ^90)
  rw [he] at hh ⊢
  linarith

end Integration

end OnlineMetricMatching.SegmentGuides
