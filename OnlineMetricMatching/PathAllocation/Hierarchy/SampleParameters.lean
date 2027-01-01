module

public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParametersSize
public import OnlineMetricMatching.PathAllocation.Lift.Lift
public import OnlineMetricMatching.PathAllocation.Charge.RowCharge
import Mathlib.Tactic.GCongr

/-!
# Common parameters for lifting and charging

`bounds` uses the directly testable condition on the integer height.
`eventually_bounds` supplies one absolute cutoff independent of all site data.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleParameters

open SampleTree Real

def beta (k : ℕ) : ℝ := 1 / (L k : ℝ) ^ 5
def rho (k : ℕ) : ℝ := 1 - 1 / (100 * L k)
def delta (k : ℕ) : ℝ := 1 / (4 * (depth k + 2 : ℝ))
def W (k : ℕ) : ℝ := 5 * depth k
def C (k : ℕ) : ℝ := 21 * L k

theorem delta_pos (k : ℕ) : 0 < delta k := by unfold delta; positivity

theorem delta_le (k : ℕ) : delta k ≤ 1 / 2 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (depth k)]
    : (2:ℝ) ≤ 4 * (depth k + 2 : ℝ))

/-- Bernoulli's inequality on the reciprocal controls all steps, including
the direct extension. -/
theorem liftCoeff_le {k j : ℕ} (hj : j ≤ depth k + 1) : liftCoeff (delta k) j ≤ 2 := by
  have hp := delta_pos k
  have hu := delta_le k
  have h : (j : ℝ) ≤ depth k + 1 := by exact_mod_cast hj
  have ht : (j : ℝ) * delta k ≤ 1/4 := by
    rw [delta, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hq : 1 - 2 * delta k ≤ (1 - delta k) / (1 + delta k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (delta k)]
  have hl : (1:ℝ)/2 ≤ ((1 - delta k) / (1 + delta k)) ^ j := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith : -1 ≤
      (1 - delta k) / (1 + delta k)) j)
    linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) j)]
  rw [← inv_inv (liftCoeff (delta k) j), inv_le_comm₀
    (inv_pos.mpr (liftCoeff_pos hp (by linarith) j)) (by norm_num)]
  simpa only [liftCoeff, ← inv_pow, inv_div, one_div] using hl

private theorem discounts {l d : ℝ} {j : ℕ} (hl : 64 ≤ l) (hj : (j : ℝ) ≤ 2*l)
    (hd : d = 1 - 1 / (100*l)) :
    1/4 ≤ d ∧ d ≤ 1 ∧ 1/2 ≤ d ^ j := by
  have hp : 0 < l := by linarith
  have h : 1 / (100*l) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd' : 1/4 ≤ d := by linarith
  refine ⟨hd', by linarith [show 0 < 1 / (100*l) by positivity], ?_⟩
  refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith : -1 ≤ d) j)
  have hm : (j : ℝ) * (1 / (100*l)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  rw [hd]
  linarith

private theorem lift_bound {k : ℕ} (hl : 64 ≤ (L k : ℝ))
    (hj : (depth k : ℝ) ≤ 2 * L k) (hr : 1/4 ≤ rho k) (hr' : rho k ≤ 1)
    (hm : 1/2 ≤ rho k ^ depth k) : LiftBudget (beta k) (delta k) (rho k) (depth k) := by
  have hp : 0 < (L k : ℝ) := by linarith
  have hb : 0 < beta k := by unfold beta; positivity
  have he : endCoeff (delta k) (depth k) ≤ 3 := by
    unfold endCoeff
    have ha := liftCoeff_le (k := k) (j := depth k + 1) le_rfl
    nlinarith [mul_le_mul_of_nonneg_right ha (delta_pos k).le, delta_le k]
  refine ⟨hb, delta_pos k, delta_le k, by linarith, hr', ?_⟩
  calc
    _ ≤ 8 * beta k * 3 * (3 * (L k : ℝ)) := by gcongr; linarith
    _ ≤ 1 / (100 * L k) * (1/2 : ℝ) := by
      have h3 : (64:ℝ)^3 ≤ (L k : ℝ)^3 := by gcongr
      unfold beta
      field_simp
      linarith
    _ ≤ _ := by
      rw [show 1 - rho k = 1 / (100 * L k) by unfold rho; ring]
      gcongr

/-- A common fifth-degree majorant suffices for all three charges. -/
private theorem charges {l j m : ℝ} (hl : 64 ≤ l) (hj : j ≤ 2*l) (hj' : 0 ≤ j)
    (hm : log m ≤ 2*l) (hm' : 1 ≤ m) :
    RowCharge.Coefficients (1/l^5) (1/(4*(j+2))) (21*l) (5*j) m l := by
  have hp : 1 ≤ l := by linarith
  have hp' : 0 < l := by linarith
  have h5 : 1 ≤ l^5 := one_le_pow₀ hp
  have hb : 1/l^5 ≤ 1 := div_le_one_of_le₀ h5 (by positivity)
  have hf : RowCharge.factor (1/(4*(j+2))) (21*l) ≤ 200000*l^2 := by
    rw [RowCharge.factor, one_div, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hj hp'.le, mul_le_mul_of_nonneg_right hl hp'.le]
  have h2 : l^2 ≤ l^5 := pow_le_pow_right₀ hp (by decide)
  have h3 : l^3 ≤ l^5 := pow_le_pow_right₀ hp (by decide)
  have h4 : l^4 ≤ l^5 := pow_le_pow_right₀ hp (by decide)
  have h10 : 40000000*l^5 ≤ l^10 := by
    rw [show 10 = 5 + 5 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (40000000:ℝ) ≤ 64^5) (by gcongr)) (by positivity)
  have hw : 5*j ≤ 10*l := by linarith
  have hlog := log_nonneg hm'
  refine ⟨by positivity, hb, by positivity, by positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ 2 + 8 * (200000*l^2) * (1 + (10*l) * (2*l)) := by gcongr
      _ ≤ _ := by linarith only [h2, h4, h5, h10]
  · rw [one_div, div_inv_eq_mul]
    rw [one_div] at hb
    calc
      _ ≤ 100*l^5 + 3*1 + 8 * (200000*l^2) * (1 + 10*l) := by gcongr
      _ ≤ _ := by linarith only [h2, h3, h5, h10]
  · linarith only [hf, h2, h5, h10]

/-- Numerical inputs to the concrete lift, route code and row comparison. -/
structure Bounds (k : ℕ) : Prop where
  positive : 0 < k
  large : 64 ≤ (L k : ℝ)
  growth : Sizes k
  scales : Powers k
  lift : LiftBudget (beta k) (delta k) (rho k) (depth k)
  row : RowCharge.Coefficients (beta k) (delta k) (C k) (W k) (M k) (L k)
  discount : 1/4 ≤ rho k
  unit : rho k ≤ 1
  power : 1/2 ≤ rho k ^ depth k
  coeff : ∀ j ≤ depth k + 1, liftCoeff (delta k) j ≤ 2
  code : 1 + 2 * (3 + log (M k) + 4 * depth k) ≤ C k
  height : (depth k : ℝ) ≤ 2 * L k
  bins : 1 ≤ M k
  log_bins : log (M k) ≤ 2 * L k
  weight : 0 ≤ W k
  weight_le : W k ≤ 10 * L k

theorem bounds {k : ℕ} (hk : 0 < k) (h : 64 ≤ L k) : Bounds k := by
  have hl : 64 ≤ (L k : ℝ) := by exact_mod_cast h
  have hj : (depth k : ℝ) ≤ 2 * L k := by exact_mod_cast depth_le k
  have hm : log (M k) ≤ 2 * L k := by linarith [log_M k]
  obtain ⟨hr, hu, hd⟩ := discounts (d := rho k) hl hj rfl
  exact ⟨hk, hl, sizes hk, powers hk, lift_bound hl hj hr hu hd,
    charges hl hj (by positivity) hm (M_lower k), hr, hu, hd,
    fun _ he => liftCoeff_le he, by unfold C; linarith, hj, M_lower k, hm,
    by unfold W; positivity, by unfold W; linarith⟩

theorem eventually_bounds : ∃ k₀ : ℕ, ∀ k ≥ k₀, Bounds k := by
  refine ⟨2 ^ (2 ^ 63 : ℕ), fun k hk => bounds ?_ (large_L (n := 63) hk)⟩
  exact lt_of_lt_of_le (by positivity) hk

end OnlineMetricMatching.PathAllocation.SampleParameters
