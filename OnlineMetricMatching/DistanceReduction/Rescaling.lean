module

public import OnlineMetricMatching.DistanceReduction.AspectReduction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rescaling to a fixed number of levels

The rescaling changes only the metric. Every assignment and policy retains its
type, and all costs, including the offline optimum, scale by the same factor. This lets the
final algorithm work with the prescribed number of dyadic levels.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

def levels (k : ℕ) := Nat.clog 2 (k ^ 2)

theorem levels_eq (k : ℕ) : levels k = ⌈2 * Real.logb 2 k⌉₊ := by
  rw [levels, ← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow]
  norm_num

theorem levels_cover (k : ℕ) : (k : ℝ)^2 ≤ 2 ^ levels k := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (k ^ 2)

theorem levels_le {k : ℕ} (hk : 1 ≤ k) :
    (levels k : ℝ) ≤ 4 * (10 + Real.log k) := by
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have ht : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  have he : Real.log k / Real.log 2 ≤ 2 * Real.log k := by
    rw [div_le_iff₀ hp]
    nlinarith
  rw [levels_eq, Real.logb]
  have hs := Nat.ceil_lt_add_one (show 0 ≤ 2 * (Real.log k / Real.log 2) by positivity)
  linarith

/-- The hypothesis needed after the two reductions. -/
def Normalized (k : ℕ) (C : ℝ) : Prop :=
  ∀ (X S : Type) [MetricSpace X] [Finite X] [Fintype S] (v : S → X),
    Surjective v → Fintype.card S ≤ k →
    (∀ x y : X, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ 2 ^ levels k) →
    ∃ p : Algorithm X S, Competitive v p C

variable {X S : Type} [MetricSpace X] {t : ℝ}

/-- Divide the metric by a positive unit of length. -/
@[instance_reducible]
def rescaled (X : Type) [MetricSpace X] (ht : 0 < t) : MetricSpace X where
  dist x y := dist x y / t
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) ht.le
  eq_of_dist_eq_zero := by
    intro x y h
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right ht.ne')

variable [Fintype S] {C : ℝ}

theorem transfer (v : S → X) (ht : 0 < t) (p : Algorithm X S)
    (hp : @Competitive X S (rescaled X ht) _ v p C) : Competitive v p C := by
  intro n x h
  have he (a : Fin n → S) : @cost X S n (rescaled X ht) v x a = cost v x a / t := by
    unfold cost
    simp only [div_eq_mul_inv, sum_mul]
    rfl
  have hs : @opt X S n (rescaled X ht) v x = opt v x / t := by
    obtain ⟨a, ha, ea, _⟩ := @exists_optimal X S n (rescaled X ht) _ v x h
    obtain ⟨b, hb, eb, _⟩ := exists_optimal v x h
    apply le_antisymm
    · rw [← eb, ← he]
      exact @opt_le X S n (rescaled X ht) v x b _ hb
    · rw [← ea, he]
      exact div_le_div_of_nonneg_right (opt_le ha) ht.le
  have hl := hp x h
  rw [hs, ← mul_div_assoc] at hl
  unfold expected Lottery.mean at hl ⊢
  apply (div_le_div_iff_of_pos_right ht).mp
  simp only [he, div_eq_mul_inv, sum_mul, mul_assoc] at hl ⊢
  exact hl

theorem normalized_reduction {k : ℕ} (h : Normalized k C) : SmallAspect k C := by
  intro X S m _ _ v hv hk hs
  obtain ⟨t, ht, hs⟩ := hs
  have hz : ∀ x y : X, x ≠ y →
      1 ≤ dist x y / t ∧ dist x y / t ≤ 2 ^ levels k := by
    intro x y hn
    obtain ⟨hl, hu⟩ := hs x y hn
    rw [le_div_iff₀ ht, one_mul, div_le_iff₀ ht]
    exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right (levels_cover k) ht.le)⟩
  obtain ⟨p, hp⟩ := @h X S (rescaled X ht) _ _ v hv hk hz
  exact ⟨p, transfer v ht p hp⟩

/-- Complete reduction to the normalized class. The ambient metric may be infinite. -/
theorem reduce_to_normalized [Nonempty S] (v : S → X) (hc : 1 ≤ C)
    (h : Normalized (Fintype.card S) C) :
    ∃ p : Algorithm X S, Competitive v p (1 + 24 * C) :=
  aspect_reduction v (normalized_reduction h) hc

end OnlineMetricMatching
