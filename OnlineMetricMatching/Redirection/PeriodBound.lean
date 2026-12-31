module

public import OnlineMetricMatching.Redirection.ExpectedCost

/-!
# The period and the iterated logarithm

The period times the rounded scale costs at most six times the original
scale to the four-thirds power. The iterated logarithm enters six times in
the path estimate, once in the toll and twice in each guide estimate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {k : ℕ}

lemma scale_log (hk : 1 ≤ k) : 1 + log (K k) ≤ 2 * Scales.ell k := by
  have ht := log_le_log (K_pos k) (K_upper hk)
  rw [log_mul (by norm_num) (Scales.K_pos hk).ne'] at ht
  unfold Scales.ell
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Scales.logK_pos hk]

lemma factor_bound (hk : 1 ≤ k) : guideFactor k ≤ 10 ^ 11 * Scales.ell k ^ 6 := by
  have he := Scales.ell_ge hk
  have hq : (q k + 1 : ℝ) ≤ 7 * Scales.ell k := by linarith [q_bound k,scale_log hk]
  unfold guideFactor pathLoss decayLoss
  linarith [pow_le_pow_left₀ (by positivity) hq 6,one_le_pow₀ (n := 6) he]

lemma toll_bound (hk : 1 ≤ k) : tollFactor k ≤ 1300 * Scales.ell k := by
  unfold tollFactor
  linarith [lengthLoss_le k,q_bound k,scale_log hk,Scales.ell_ge hk]

/-- The derivative and distance estimates each cost two powers of the iterated logarithm. -/
def quadratic (k : ℕ) (C : ℝ) := 0 ≤ C ∧ C ≤ 10 ^ 19 * Scales.ell k ^ 2

variable {C E : ℝ}

lemma loss_bound (hk : 1 ≤ k) (hc : quadratic k C) (he : quadratic k E) :
    auxiliaryFactor k C * E ≤ 10 ^ 54 * Scales.ell k ^ 11 := by
  have := Scales.ell_ge hk
  have ht := mul_le_mul (toll_bound hk) hc.2 hc.1 (by positivity)
  have hp : 0 ≤ tollFactor k := by unfold tollFactor lengthLoss; positivity
  have hg := mul_le_mul (factor_bound hk) (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4))
    (mul_nonneg (mul_nonneg hp hc.1) (by norm_num)) (by positivity)
  apply (mul_le_mul hg he.2 he.1 (by positivity)).trans
  linarith [show 0 ≤ Scales.ell k ^ 11 by positivity]

lemma period_bound (hk : 1 ≤ k) : m k * K k ≤ 6 * Scales.K k ^ (4/3 : ℝ) := by
  have hp := Scales.K_pos hk
  have hm := m_pos k
  have ht := K_pos k
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,mul_pow,← rpow_mul_natCast hp.le,
    show (4/3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,rpow_natCast]
  apply (mul_le_mul_of_nonneg_right (cube k).2.le (by positivity : 0 ≤ K k ^ 3)).trans
  linarith [pow_le_pow_left₀ ht.le (K_upper hk) 4,show 0 ≤ Scales.K k ^ 4 by positivity]

theorem ratio_bound (hk : 1 ≤ k) (hc : quadratic k C) (he : quadratic k E) :
    1 + 24 * (1 + auxiliaryFactor k C * E * m k * K k) ≤
      10 ^ 57 * Scales.K k ^ (4/3 : ℝ) * Scales.ell k ^ 11 := by
  have hp := Scales.K_pos hk
  have hm := m_pos k
  have hK := K_pos k
  have h := Scales.ell_ge hk
  have ht := mul_le_mul (loss_bound hk hc he) (period_bound hk) (by positivity) (by positivity)
  have hl := one_le_rpow (show 1 ≤ Scales.K k by linarith [Scales.K_ge hk])
    (by norm_num : (0:ℝ) ≤ 4/3)
  linarith [one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (n := 11) h)]

end OnlineMetricMatching.SegmentGuides.Online
