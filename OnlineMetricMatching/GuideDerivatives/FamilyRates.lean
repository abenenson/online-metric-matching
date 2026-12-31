module

public import OnlineMetricMatching.GuideDerivatives.SeparationCost
public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace

/-!
# The logarithmic loss for the winning derivative

Packing bounds the logarithm of the family size by four times the
arriving growth weight. That factor cancels against the same weight in
the price. The remaining loss is quadratic in the common logarithmic
factor, including the number of active hinges.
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


def derivativeLoss (k : ℕ) : ℝ := 10^5 * Scales.ell k ^ 2

namespace Competition
open Real

lemma log_bound (hk : 1 ≤ k) : 1 + log (K k) ≤ 2 * Scales.ell k := by
  have hp : 0 < Scales.K k := by linarith [K_pos k,K_upper hk]
  have ht := log_le_log (K_pos k) (K_upper hk)
  rw [log_mul (by norm_num) hp.ne'] at ht
  have he := Scales.ell_ge hk
  unfold Scales.ell at he ⊢
  linarith [log_two_lt_d9]

lemma hinge_bound (hk : 1 ≤ k) : (hingeCount k : ℝ) ≤ 16 * Scales.ell k := by
  simp only [hingeCount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith [q_bound k,log_bound hk,Scales.ell_ge hk]

lemma singleton_bound (hk : 1 ≤ k) : rate k 1 ≤ 200 * Scales.ell k := by
  simp only [rate,Nat.cast_one,log_one,mul_zero,add_zero]
  linarith [log_bound hk]

lemma singleton_loss (hk : 1 ≤ k) : rate k 1 ≤ derivativeLoss k := by
  unfold derivativeLoss
  nlinarith [singleton_bound hk,Scales.ell_ge hk]

lemma family_bound (hk : 1 ≤ k) (hn : Valid k u σ N) (hj : j ∈ Scales.levels k) (x : X) :
    rate k (N j (group k u σ j x)).count ≤ 208 * Scales.ell k * a k u j x := by
  have hc : log ((N j (group k u σ j x)).count : ℝ) ≤ 4 * a k u j x :=
    (hn.colors j (Nat.le_of_lt_succ (mem_range.mp hj)) _).2
  have ha := a_ge k u j x
  have he := Scales.ell_ge hk
  have h₁ := le_mul_of_one_le_right (zero_le_one.trans he) ha
  have h₂ := le_mul_of_one_le_left (zero_le_one.trans ha) he
  unfold rate
  linarith [log_bound hk]

lemma combined_loss (hk : 1 ≤ k) (hn : Valid k u σ N) (hj : j ∈ Scales.levels k) (x : X) :
    2 * (hingeCount k * rate k (N j (group k u σ j x)).count + rate k 1) ≤
      derivativeLoss k * a k u j x := by
  have he := Scales.ell_ge hk
  have hp := zero_le_one.trans he
  have hm := mul_le_mul (hinge_bound hk) (family_bound hk hn hj x)
    (zero_le_one.trans (Integration.rate_ge _)) (by positivity)
  have ht : Scales.ell k ≤ Scales.ell k ^ 2 * a k u j x :=
    (show Scales.ell k ≤ Scales.ell k ^ 2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) (a_ge ..))
  unfold derivativeLoss
  linarith only [hm,ht,hp,singleton_bound hk]

end Competition

end OnlineMetricMatching.SegmentGuides
