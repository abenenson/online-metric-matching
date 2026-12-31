module

public import OnlineMetricMatching.BelowCut.GeometricDecay
public import OnlineMetricMatching.GrowthAndCuts.BallGrowth

/-!
# Summing the truncated geometric growth

Use the same estimate for depth within a subtree and for distance below
a cut. Up to the cutoff, growth cancels the geometric factor. Beyond it,
the global bound leaves a geometric tail with a quadratic weight.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical



def decayLoss (k : ℕ) := 16 * (q k + 1 : ℝ) ^ 3

lemma decayLoss_ge (k : ℕ) : 1 ≤ decayLoss k := by
  unfold decayLoss
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))

lemma decay_bound (k b : ℕ) {v : ℝ} (hv : 1 ≤ v) (f : ℕ → ℝ)
    (hg : ∀ d ∈ Icc 1 b, f d ≤ 2 ^ q k * v)
    (hl : ∀ d ∈ Icc 1 b, f d ≤ 2 ^ d * v) :
    1 + ∑ d ∈ Icc 1 b, Scales.decay d * f d ≤ decayLoss k * v := by
  have hp : 0 ≤ v := by linarith
  let S := Icc 1 b
  let A := (q k + 1 : ℝ) ^ 2 * v
  have ha : 0 ≤ A := by unfold A; positivity
  have hs : ∑ d ∈ S, (if d ≤ q k then A else 0) ≤ q k * A := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) ha
    apply le_trans (card_le_card (t := Icc 1 (q k)) ?_) (by simp)
    exact fun d hd ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have ht : (∑ d ∈ S, if q k < d then Scales.decay d else 0) * (2 ^ q k * v) ≤
      Scales.tailPoly (q k) * v := by
    rw [← sum_filter,show S.filter (fun d ↦ q k < d) = Ioc (q k) b by ext; simp [S]; omega]
    apply (mul_le_mul_of_nonneg_right (Scales.decay_tail ..) (by positivity : 0 ≤ (2:ℝ)^q k * v)).trans
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  apply le_trans (b := 1 + ∑ d ∈ S, ((if d ≤ q k then A else 0) +
    (if q k < d then Scales.decay d else 0) * (2 ^ q k * v)))
  · refine add_le_add le_rfl (sum_le_sum fun d hd ↦ ?_)
    have h₀ : 0 ≤ Scales.decay d := by unfold Scales.decay; positivity
    by_cases h : d ≤ q k
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),zero_mul,add_zero]
      apply (mul_le_mul_of_nonneg_left (hl d hd) h₀).trans
      rw [show Scales.decay d * (2^d * v) = (d+1 : ℝ)^2 * v by unfold Scales.decay; field_simp]
      exact mul_le_mul_of_nonneg_right (by gcongr) hp
    rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add]
    exact mul_le_mul_of_nonneg_left (hg d hd) h₀
  rw [sum_add_distrib,← sum_mul]
  apply (add_le_add le_rfl (add_le_add hs ht)).trans
  unfold decayLoss Scales.tailPoly A
  linarith [show 0 ≤ (q k : ℝ) * v by positivity,show 0 ≤ (q k : ℝ)^2 * v by positivity,
    show 0 ≤ (q k : ℝ)^3 * v by positivity]

end OnlineMetricMatching.SegmentGuides
