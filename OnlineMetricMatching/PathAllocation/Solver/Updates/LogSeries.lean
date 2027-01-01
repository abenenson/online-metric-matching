module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite logarithm enclosures

`remainder` bounds the positive tail by a geometric series. `bounds` uses the
same partial sum for both signs of the logarithm, including at the endpoints.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LogSeries
open Finset

/-- The first `n` terms of the series for the negative logarithm. -/
def partialSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (1 - x) ^ (i + 1) / ((i : ℝ) + 1)

theorem partialSum_succ (x : ℝ) (n : ℕ) :
    partialSum x (n + 1) = partialSum x n + (1 - x) ^ (n + 1) / ((n : ℝ) + 1) :=
  sum_range_succ _ _

/-- Each omitted denominator is at least `n+1`, even for the empty sum. -/
theorem remainder {x : ℝ} (hx : 0 < x) (h : x ≤ 1) (n : ℕ) :
    0 ≤ -Real.log x - partialSum x n ∧
    -Real.log x - partialSum x n ≤ 1 / (((n : ℝ) + 1) * x) := by
  have hz := sub_nonneg.mpr h
  have hu : 1 - x < 1 := by linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hz).trans_lt hu)
  rw [sub_sub_cancel] at hs
  have ht := (hasSum_nat_add_iff' n).mpr hs
  refine ⟨hasSum_le (fun i ↦ by positivity) hasSum_zero ht, ?_⟩
  have hg := (hasSum_geometric_of_lt_one hz hu).div_const ((n : ℝ) + 1)
  rw [sub_sub_cancel, ← one_div, div_div, mul_comm x] at hg
  refine hasSum_le ?_ ht hg
  intro i
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by push_cast; linarith)
  exact pow_le_pow_of_le_one hz hu.le (by omega)

/-- Reduce to the interval (0,1] by taking a reciprocal when necessary. -/
def argument (x : ℝ) := if x ≤ 1 then x else 1 / x

/-- A computable error bound for both endpoints. -/
def width (x : ℝ) (n : ℕ) := 1 / (((n : ℝ) + 1) * argument x)

/-- The lower endpoint for log. -/
def lower (x : ℝ) (n : ℕ) :=
  if x ≤ 1 then 0 - (partialSum (argument x) n + width x n)
  else partialSum (argument x) n

/-- The upper endpoint for log. -/
def upper (x : ℝ) (n : ℕ) :=
  if x ≤ 1 then 0 - partialSum (argument x) n
  else partialSum (argument x) n + width x n

/-- The same endpoints, negated and exchanged, enclose the negative logarithm. -/
theorem bounds {B x : ℝ} (hB : 0 < B) (hl : 1 / B ≤ x) (hu : x ≤ B) (n : ℕ) :
    lower x n ≤ Real.log x ∧ Real.log x ≤ upper x n ∧
    -upper x n ≤ -Real.log x ∧ -Real.log x ≤ -lower x n ∧
    upper x n - lower x n ≤ B / ((n : ℝ) + 1) := by
  have hx := lt_of_lt_of_le (one_div_pos.mpr hB) hl
  have ha : 1 / B ≤ argument x ∧ argument x ≤ 1 := by
    unfold argument
    split
    · exact ⟨hl, by assumption⟩
    · exact ⟨one_div_le_one_div_of_le hx hu, (div_le_iff₀ hx).mpr (by linarith)⟩
  have hp := lt_of_lt_of_le (one_div_pos.mpr hB) ha.1
  have hw : width x n ≤ B / ((n : ℝ) + 1) := by
    unfold width
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := (div_le_iff₀ hB).mp ha.1
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_add_one_pos (α := ℝ) n).le]
  obtain ⟨h₁, h₂⟩ := remainder hp ha.2 n
  change -Real.log (argument x) - _ ≤ width x n at h₂
  unfold lower upper
  by_cases he : x ≤ 1
  · have e : Real.log (argument x) = Real.log x := by simp [argument, he]
    simp only [ite_eq_left he]
    constructor <;> repeat' first | constructor | linarith
  · have e : Real.log (argument x) = -Real.log x := by simp [argument, he, one_div]
    simp only [ite_eq_right he]
    constructor <;> repeat' first | constructor | linarith

/-- With integral bound and precision parameters the product suffices as loop count. -/
theorem precision {B D n : ℕ} (hd : 0 < D) (hn : B * D ≤ n) :
    (B : ℝ) / ((n : ℝ) + 1) ≤ 1 / D := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (show (B : ℝ) * D ≤ n by exact_mod_cast hn).trans (by linarith)

end OnlineMetricMatching.PathAllocation.LogSeries
