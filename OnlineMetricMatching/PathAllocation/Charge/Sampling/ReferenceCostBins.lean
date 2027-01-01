module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeSum
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Marked distance bins

`xi_sum` telescopes a bounded potential through the dyadic scales. The
same potential handles the unique bin containing the mark. `bins_bound`
applies the individual expected budget bounds to both parts of the charge.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped BigOperators

namespace OnlineMetricMatching.PathAllocation.ReferenceCost

open RowCharge

/-- Physical distance cost at a positive mark, also defined at distance zero. -/
def target (R d : ℝ) := R + d * (1 + max 0 (log (d/R)))

theorem mark_le_target {R d : ℝ} (hd : 0 ≤ d) : R ≤ target R d :=
  le_add_of_nonneg_right (mul_nonneg hd (by positivity))

private def potential (R a : ℝ) := if a ≤ R then a else 3 * R - 2 * R ^ 2 / a

private lemma step {R a : ℝ} (hr : 0 < R) (ha : 0 < a) :
    64 * (xi a R * a) ≤ potential R (2*a) - potential R a := by
  unfold xi potential
  by_cases h : a ≤ R
  · rw [ite_eq_left h]
    have hb : 64 * (1 / 64 * min (a/R) ((R/a)^2) * a) ≤ a := by
      have ht := (min_le_left (a/R) ((R/a)^2)).trans ((div_le_one hr).mpr h)
      linarith [mul_le_mul_of_nonneg_right ht ha.le]
    apply hb.trans
    split_ifs with k
    · linarith
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*a-R by linarith)]
  rw [ite_eq_right h, ite_eq_right (show ¬2*a ≤ R by linarith)]
  have ht := mul_le_mul_of_nonneg_right (min_le_right (a/R) ((R/a)^2)) ha.le
  calc
    _ ≤ (R/a)^2 * a := by linarith
    _ = _ := by field_simp; ring

private lemma partial_sum (n : ℕ) {R : ℝ} (hr : 0 < R) :
    64 * (∑ i ∈ range n, xi (2^i) R * 2^i) ≤ potential R (2^n) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, pow_zero, potential, div_one]
    split <;> nlinarith
  | succ n ih =>
    rw [sum_range_succ, pow_succ', mul_add]
    linarith only [ih, step hr (show (0:ℝ) < 2^n by positivity)]

variable {A Ω : Type*} [Fintype A] [Fintype Ω]

/-- Any finite set of distinct nonnegative dyadic exponents is allowed. -/
theorem xi_sum (idx : A → ℕ) (hi : Function.Injective idx) {R : ℝ} (hr : 0 < R) :
    ∑ a, xi (2 ^ idx a) R * 2 ^ idx a ≤ R := by
  let n := univ.sup idx + 1
  have hsub : univ.image idx ⊆ range n := by
    intro i h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup ha))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ xi (2^i) R * 2^i) hsub
    (fun i _ _ ↦ mul_nonneg (xi_mem (by positivity) hr).1.le (by positivity))
  rw [sum_image hi.injOn] at h
  have hu : potential R (2^n) ≤ 3 * R := by
    unfold potential
    split
    · linarith
    exact sub_le_self _ (by positivity)
  linarith only [h, partial_sum n hr, hu, hr]

/-- The log loss for the realized bin. Only the lower endpoint is needed. -/
theorem xi_loss {a R d : ℝ} (hr : 0 < R) (ha : 0 < a) (had : a ≤ d) :
    a * loss (xi a R) ≤ 64 * target R d := by
  have hd := ha.trans_le had
  have hlog : log (64 : ℝ) ≤ 63 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]
  have hn := le_max_left (0 : ℝ) (log (d/R))
  unfold target loss xi
  rw [log_mul (by norm_num) (by positivity), one_div, log_inv]
  rcases min_choice (a/R) ((R/a)^2) with h|h
  · rw [h]
    have hu := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hr ha)) ha.le
    rw [sub_mul, div_mul_cancel₀ _ ha.ne', log_div hr.ne' ha.ne'] at hu
    rw [log_div ha.ne' hr.ne']
    linarith only [hu, mul_le_mul_of_nonneg_left hlog ha.le, had, hd, hr, mul_nonneg hd.le hn]
  rw [h, log_pow, log_div hr.ne' ha.ne', Nat.cast_ofNat]
  have hl := (log_le_log (div_pos ha hr) (div_le_div_of_nonneg_right had hr.le)).trans
    (le_max_right 0 _)
  rw [log_div ha.ne' hr.ne'] at hl
  linarith only [mul_le_mul_of_nonneg_left hl ha.le, mul_le_mul_of_nonneg_left hlog ha.le,
    mul_le_mul_of_nonneg_right had hn, mul_nonneg hd.le hn, had, hd, hr]

/-- Sum the fixed and realized bin charges using the individual estimates (1). -/
theorem bins_bound (idx : A → ℕ) (hi : Function.Injective idx) (F : Ω → A → ℝ)
    {R d B : ℝ} (hr : 0 < R) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hf : ∀ a, (𝔼 t, F t a) ≤ B * 2 ^ idx a) (bin : Option A)
    (hbin : ∀ a, bin = some a → 2 ^ idx a ≤ d) :
    (𝔼 t, ((∑ a, xi (2 ^ idx a) R * F t a) +
      binLoss (F t) (fun a ↦ xi (2 ^ idx a) R) bin)) ≤ 65 * B * target R d := by
  rw [expect_add_distrib, expect_sum_comm]
  have h₁ : (∑ a, 𝔼 t, xi (2 ^ idx a) R * F t a) ≤ B * target R d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((xi_sum idx hi hr).trans (mark_le_target hd)) hb)
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← mul_expect, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hf a) (xi_mem (by positivity) hr).1.le
  cases bin with
  | none =>
    simp only [binLoss]
    rw [show (𝔼 _ : Ω, (0:ℝ)) = 0 by simp [expect], add_zero]
    linarith [mul_nonneg hb (hr.le.trans (mark_le_target hd))]
  | some a =>
    simp only [binLoss, ← expect_mul]
    have hx := xi_mem (show (0:ℝ) < 2 ^ idx a by positivity) hr
    have h₂ := mul_le_mul_of_nonneg_right (hf a) (loss_nonneg ⟨hx.1.le,hx.2⟩)
    linarith only [h₁,h₂, mul_le_mul_of_nonneg_left
      (xi_loss hr (by positivity) (hbin a rfl)) hb]

end OnlineMetricMatching.PathAllocation.ReferenceCost
