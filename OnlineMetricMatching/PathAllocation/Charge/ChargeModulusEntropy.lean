module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeOffer

/-!
# Square-root continuity of the entropy terms

`mul_log` estimates both signs of the increment on a closed interval.
The supporting line at the square root of a small mass gives the endpoint
bound without a lower cutoff. `binary` applies it to both complementary masses.
-/

@[expose] public section
noncomputable section

open Real Set

namespace OnlineMetricMatching.PathAllocation.ChargeModulus

variable {x y U E : ℝ}

/-- A bounded displacement costs at most a constant times the square root
of any upper bound on the displacement, even if that bound is large. -/
theorem displacement (hu : 1 ≤ U) (hx : x ∈ Icc (0 : ℝ) U) (hy : y ∈ Icc (0 : ℝ) U)
    (he : |x-y| ≤ E) : |x-y| ≤ U * √E := by
  have h : |x-y| ≤ U := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
  have hs : √|x-y| ≤ U := (sqrt_le_left (by linarith)).mpr (by nlinarith)
  calc
    _ = √|x-y| * √|x-y| := (mul_self_sqrt (abs_nonneg _)).symm
    _ ≤ _ := mul_le_mul hs (sqrt_le_sqrt he) (sqrt_nonneg _) (by linarith)

/-- Specialization to probabilities. -/
theorem unit_displacement (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (he : |x-y| ≤ E) : |x-y| ≤ √E := by
  simpa only [one_mul] using displacement le_rfl hx hy he

private lemma endpoint (hx : 0 ≤ x) : -(2 * √x) ≤ x * log x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have ht := RowCharge.tangent hx (sqrt_pos.mpr h)
  rw [negMulLog_eq_neg, RowCharge.loss, log_sqrt hx] at ht
  linarith

private lemma along (hx : 0 ≤ x) (hxy : x ≤ y) : x * log x ≤ x * log y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log h hxy) hx

private lemma ordered (hu : 1 ≤ U) (hx : x ∈ Icc (0 : ℝ) U) (hy : y ∈ Icc (0 : ℝ) U)
    (he : |x-y| ≤ E) (h : y ≤ x) :
    |x * log x - y * log y| ≤ 2 * U^2 * √E := by
  have hd := sub_nonneg.mpr h
  have hw := displacement hu hx hy he
  rw [abs_of_nonneg hd] at he hw
  have hbig : 1 ≤ U^2 := one_le_pow₀ hu
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₁ := along hd (sub_le_self x hy.1)
    have h₂ := along hy.1 h
    have h₃ := sqrt_le_sqrt he
    linarith only [h₁,h₂,h₃,endpoint hd,
      mul_le_mul_of_nonneg_right hbig (sqrt_nonneg E)]
  rcases hx.1.eq_or_lt with h0|h0
  · have hz : y = 0 := by linarith [hy.1]
    simp only [hz, ← h0, zero_mul, sub_zero]
    positivity
  have ht := RowCharge.tangent hy.1 h0
  rw [negMulLog_eq_neg, RowCharge.loss] at ht
  have hl : log x ≤ U - 1 := (log_le_sub_one_of_pos h0).trans (by linarith [hx.2])
  linarith only [ht, mul_le_mul_of_nonneg_left hl hd,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ U by linarith),
    show 0 ≤ U^2 * √E by positivity]

/-- Quantitative modulus on [0,U], including both endpoints. -/
theorem mul_log (hu : 1 ≤ U) (hx : x ∈ Icc (0 : ℝ) U) (hy : y ∈ Icc (0 : ℝ) U)
    (he : |x-y| ≤ E) : |x * log x - y * log y| ≤ 2 * U^2 * √E := by
  rcases le_total y x with h|h
  · exact ordered hu hx hy he h
  rw [abs_sub_comm] at he ⊢
  exact ordered hu hy hx he h

/-- Binary entropy has an absolute square-root modulus. -/
theorem binary (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (he : |x-y| ≤ E) : |binEntropy x - binEntropy y| ≤ 4 * √E := by
  have h := mul_log le_rfl hx hy he
  have hc := mul_log (U := 1) (x := 1-x) (y := 1-y) le_rfl
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩ ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
    (show |1-x-(1-y)| ≤ E by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact he)
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_eq_neg]
  rw [abs_le] at h hc ⊢
  constructor <;> linarith

end OnlineMetricMatching.PathAllocation.ChargeModulus
