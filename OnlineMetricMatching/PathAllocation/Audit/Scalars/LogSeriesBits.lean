module

public import OnlineMetricMatching.PathAllocation.Execution.Language.GridArithmetic
public import Mathlib.Data.Nat.Log

/-!
# Integer sizes in the elementary arithmetic

`Fits b x` exhibits a signed numerator and a positive denominator, each of
magnitude at most `2^b`. Reduction to lowest terms is unnecessary. The
series and grid bounds concern these representations, independently of the
cost of simulating integer instructions on a bit machine.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

/-- A rational representation with an inclusive magnitude bound in both fields. -/
def Fits (b : ℕ) (x : ℝ) : Prop :=
  ∃ a d : ℤ, 0 < d ∧ |a| ≤ 2 ^ b ∧ d ≤ 2 ^ b ∧ x = (a : ℝ) / d

variable {b c n j : ℕ} {x y : ℝ}

namespace Fits

theorem mono (h : Fits b x) (hbc : b ≤ c) : Fits c x := by
  obtain ⟨a, d, hd, ha, hu, he⟩ := h
  have hp : (2 : ℤ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hbc
  exact ⟨a, d, hd, ha.trans hp, hu.trans hp, he⟩

theorem one : Fits 0 1 := ⟨1, 1, by norm_num⟩

theorem zero : Fits 0 0 := ⟨0, 1, by norm_num⟩

theorem of_nat (hj : j ≤ n) : Fits (Nat.clog 2 n) (j : ℝ) := by
  refine ⟨j, 1, by norm_num, ?_, one_le_pow₀ (by norm_num), by simp⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hj.trans (Nat.le_pow_clog (by decide : 1 < 2) n)

theorem neg (h : Fits b x) : Fits b (-x) := by
  obtain ⟨a, d, hd, ha, hu, rfl⟩ := h
  exact ⟨-a, d, hd, by simpa using ha, hu, by simp [neg_div]⟩

theorem inv (h : Fits b x) (hp : 0 < x) : Fits b (1 / x) := by
  obtain ⟨a, d, hd, ha, hu, rfl⟩ := h
  have hpos : 0 < a := by
    rw [lt_div_iff₀ (by positivity), zero_mul] at hp
    exact_mod_cast hp
  exact ⟨d, a, hpos, by rwa [abs_of_pos hd], (le_abs_self a).trans ha, by simp [one_div]⟩

theorem mul (h : Fits b x) (g : Fits c y) : Fits (b + c) (x * y) := by
  obtain ⟨a, d, hd, ha, hu, rfl⟩ := h
  obtain ⟨u, v, hv, hi, hj, rfl⟩ := g
  refine ⟨a * u, d * v, by positivity, ?_, ?_, by push_cast; rw [div_mul_div_comm]⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha hi (abs_nonneg _) (by positivity)
  · rw [pow_add]
    exact mul_le_mul hu hj hv.le (by positivity)

theorem add (h : Fits b x) (g : Fits c y) : Fits (b + c + 1) (x + y) := by
  obtain ⟨a, d, hd, ha, hu, rfl⟩ := h
  obtain ⟨u, v, hv, hi, hj, rfl⟩ := g
  refine ⟨a * v + d * u, d * v, by positivity, ?_, ?_, ?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hv, pow_succ, pow_add, mul_two]
    exact add_le_add (mul_le_mul ha hj hv.le (by positivity))
      (mul_le_mul hu hi (abs_nonneg _) (by positivity))
  · rw [pow_succ, pow_add]
    exact (mul_le_mul hu hj hv.le (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))
  · push_cast
    field_simp

theorem div (h : Fits b x) (g : Fits c y) (hp : 0 < y) : Fits (b + c) (x / y) := by
  simpa only [div_eq_mul_inv, one_mul] using h.mul (g.inv hp)

theorem pow (h : Fits b x) (j : ℕ) : Fits (j * b) (x ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul h

end Fits

namespace LogSeries

theorem argument_fits (h : Fits b x) (hp : 0 < x) : Fits b (argument x) := by
  unfold argument
  split
  · exact h
  · exact h.inv hp

/-- Repeated multiplication by the same rational increases the field bound linearly. -/
theorem power_fits (h : Fits b x) (j : ℕ) : Fits (j * (b + 1)) ((1 - x) ^ j) := by
  have hg : Fits (b + 1) (1 - x) := by
    simpa only [zero_add, sub_eq_add_neg] using Fits.one.add h.neg
  exact hg.pow j

/-- One upper bound for every term up through the prescribed count. -/
theorem term_fits (h : Fits b x) (hj : j < n) :
    Fits (n * (b + 1) + Nat.clog 2 (n + 1))
      ((1 - x) ^ (j + 1) / ((j : ℝ) + 1)) := by
  have hg := Fits.of_nat (show j + 1 ≤ n + 1 by omega)
  rw [Nat.cast_add_one] at hg
  exact ((power_fits h (j + 1)).div hg (by positivity)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _)

/-- Adding successive fractions without cancellation costs at most one extra
bit for the carry on each addition. -/
theorem partialSum_fits (h : Fits b x) (hj : j ≤ n) :
    Fits (j * (n * (b + 1) + Nat.clog 2 (n + 1) + 1)) (partialSum x j) := by
  induction j with
  | zero => simpa [partialSum] using Fits.zero
  | succ j ih =>
    rw [partialSum_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact (ih (by omega)).add (term_fits h hj)

/-- The reciprocal used for the error needs only the argument and counter sizes. -/
theorem width_fits (h : Fits b x) (hp : 0 < x) (n : ℕ) :
    Fits (Nat.clog 2 (n + 1) + b) (width x n) := by
  have hc := Fits.of_nat (le_refl (n + 1))
  rw [Nat.cast_add_one] at hc
  have ha : 0 < argument x := by unfold argument; split <;> positivity
  exact (hc.mul (argument_fits h hp)).inv (by positivity)

/-- Both signed endpoint values have polynomially bounded representations. -/
theorem endpoints_fits (h : Fits b x) (hp : 0 < x) (n : ℕ) :
    let size := n * (n * (b + 1) + Nat.clog 2 (n + 1) + 1) + (Nat.clog 2 (n + 1) + b) + 1
    Fits size (lower x n) ∧ Fits size (upper x n) := by
  have hs := partialSum_fits (argument_fits h hp) (le_refl n)
  have hw := hs.add (width_fits h hp n)
  simp only [lower, upper, zero_sub]
  split
  · exact ⟨hw.neg, hs.neg.mono (by omega)⟩
  · exact ⟨hs.mono (by omega), hw⟩

end LogSeries

namespace GridArithmetic

/-- The scaled comparison target and all tested indices, followed by the
returned signed numerator and grid rational. -/
theorem grid_fits {m d i : ℕ} {q : ℝ} (h : Fits b x) (hd : 0 < d)
    (hr : Rounded m d x i q) :
    let u := Nat.clog 2 (2 * m)
    let v := Nat.clog 2 d
    Fits (b + v) (x * d) ∧ Fits (b + v + u + 1) (x * d + m) ∧
    (∀ j : ℕ, j ≤ 2 * m → Fits u (j : ℝ)) ∧
    Fits (u + u + 1) ((i : ℝ) - m) ∧ Fits (u + u + 1 + v) q := by
  have hm := Fits.of_nat (show m ≤ 2 * m by omega)
  have hv := Fits.of_nat (le_refl d)
  have hx := h.mul hv
  have hi := (Fits.of_nat hr.1).add hm.neg
  rw [← sub_eq_add_neg] at hi
  exact ⟨hx, hx.add hm, fun _ hj ↦ Fits.of_nat hj, hi, hr.2.1.symm ▸ hi.div hv (by positivity)⟩

end GridArithmetic
end OnlineMetricMatching.PathAllocation
