module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Signed grid rounding for both the natural ceiling and the bounded search. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.GridArithmetic

/-- A signed grid represented by a natural index and a fixed offset. -/
def point (m d i : ℕ) : ℝ := ((i : ℝ) - m) / d

/-- Location, range and one-sided error of the returned value. -/
def Rounded (m d : ℕ) (x : ℝ) (i : ℕ) (q : ℝ) : Prop :=
  i ≤ 2 * m ∧ q = point m d i ∧ -(m : ℝ) / d ≤ q ∧ q ≤ (m : ℝ) / d ∧
  x ≤ q ∧ q < x + 1 / (d : ℝ)

/-- Once the index brackets the translated input, both implementations
have the same range and one-sided error. -/
theorem rounded_of_index {m d i : ℕ} {x : ℝ} (hd : 0 < d) (hi : i ≤ 2 * m)
    (hl : x * d + m ≤ i) (hu : (i : ℝ) < x * d + m + 1) :
    Rounded m d x i (point m d i) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hi' : (i : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hi
  refine ⟨hi, rfl, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) hp.le
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · exact (le_div_iff₀ hp).mpr (by linarith)
  · rw [point, div_lt_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

end OnlineMetricMatching.PathAllocation.GridArithmetic
