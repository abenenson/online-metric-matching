module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.ReferenceCostBins
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.ReferenceCostNames
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expected tree distance and reference payment

`tree_bound` applies the weighted ball estimate at a geometric family of
radii. A single covering radius, chosen independently of the tape, accounts
for the nonhome contributions at every level.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped BigOperators Classical

namespace OnlineMetricMatching.PathAllocation.ReferenceCost

open RowCharge

private lemma cover {R d : ℝ} (n : ℕ) (hd : d ≤ R * 2^n) :
    ∃ i ≤ n, d ≤ R * 2^i ∧ (i = 0 ∨ R * 2^i ≤ 2*d) := by
  induction n with
  | zero => exact ⟨0, le_rfl, hd, Or.inl rfl⟩
  | succ n ih =>
    by_cases h : d ≤ R * 2^n
    · obtain ⟨i,hi,h'⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h'⟩
    exact ⟨n+1, le_rfl, hd, Or.inr (by rw [pow_succ]; linarith)⟩

private lemma overhead {R d : ℝ} (hr : 0 < R) (hd : 0 ≤ d) {i : ℕ}
    (hi : i = 0 ∨ R * 2^i ≤ 2*d) :
    (4 + 4 * log ((2:ℝ)^i)) * (R * 2^i) ≤ 16 * target R d := by
  rcases hi with rfl|hi
  · simp only [pow_zero, log_one]
    linarith [mark_le_target (R := R) hd]
  have hd' : 0 < d := by linarith [show 0 < R * 2^i by positivity]
  have he : (2:ℝ)^i ≤ 2 * (d/R) := by rw [← mul_div_assoc, le_div_iff₀ hr]; linarith
  have hlog := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity)] at hlog
  have hn := le_max_left (0:ℝ) (log (d/R))
  have hu : 4 + 4 * log ((2:ℝ)^i) ≤ 8 * (1 + max 0 (log (d/R))) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
      le_max_right (0:ℝ) (log (d/R))]
  unfold target
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ R * 2^i by positivity),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 8 * (1 + max 0 (log (d/R))) by positivity), hr]

variable {Ω I V : Type*} [Fintype Ω] [Fintype I]

private lemma home_sum (w : I → ℝ) (s : Ω → I → ℕ → Finset V)
    {B R : ℝ} (hb : 0 ≤ B) (hr : 0 < R)
    (h : ∀ j : ℕ, (𝔼 t, ∑ k, w k * score (s t k j)) ≤ B * (R * 2^j)) (n : ℕ) :
    (𝔼 t, ∑ k, w k * (∑ j ∈ range (n+1), (1/4:ℝ)^j * score (s t k j))) ≤
      2 * (B * R) := by
  calc
    _ = ∑ j ∈ range (n+1), (1/4:ℝ)^j * (𝔼 t, ∑ k, w k * score (s t k j)) := by
      simp only [mul_expect, ← expect_sum_comm, mul_sum]
      refine expect_congr rfl fun t _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ j ∈ range (n+1), (1/2:ℝ)^j * (B * R) := by
      refine sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (h j)
        (show 0 ≤ (1/4:ℝ)^j by positivity)).trans_eq ?_
      rw [show (1/2:ℝ) = 1/4 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)

/-- Simultaneous charge of separation and reference loss using only the
pointwise ball estimate. The names s t k j correspond to radius R times 2^j. -/
theorem tree_bound (w : I → ℝ) (hw : ∀ k, 0 ≤ w k) (s : Ω → I → ℕ → Finset V)
    (home dest : Ω → I → V) {B R d : ℝ} (hb : 0 ≤ B) (hr : 0 < R) (hd : 0 ≤ d)
    (n : ℕ) (hn : d ≤ R * 2^n)
    (hx : ∀ t k j, home t k ∈ s t k j)
    (hy : ∀ t k j, d ≤ R * 2^j → dest t k ∈ s t k j)
    (h : ∀ j : ℕ, (𝔼 t, ∑ k, w k * score (s t k j)) ≤ B * (R * 2^j)) :
    (𝔼 t, ∑ k, w k * (cut (home t k) (dest t k) +
      2 * loss (referenceLaw (s t k) n (dest t k)))) ≤ 20 * B * target R d := by
  obtain ⟨i,hi,hy',ho⟩ := cover n hn
  let A := 4 + 4 * log ((2:ℝ)^i)
  have ha : 0 ≤ A := by
    have := log_nonneg (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := i))
    unfold A
    positivity
  calc
    _ ≤ 𝔼 t, (2 * (∑ k, w k * ∑ j ∈ range (n+1), (1/4:ℝ)^j * score (s t k j)) +
        A * (∑ k, w k * score (s t k i))) := by
      refine expect_le_expect fun t _ ↦ ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      rw [mul_left_comm 2, mul_left_comm A, ← mul_add]
      exact mul_le_mul_of_nonneg_left (level_cost (hx t k) hi (hy t k i hy')) (hw k)
    _ ≤ _ := by
      rw [expect_add_distrib, ← mul_expect, ← mul_expect]
      have hh := home_sum w s hb hr h n
      have hu : A * (R * 2^i) ≤ 16 * target R d := overhead hr hd ho
      linarith only [hh, mul_le_mul_of_nonneg_left (h i) ha,
        mul_le_mul_of_nonneg_left hu hb, mul_le_mul_of_nonneg_left
          (mark_le_target (R := R) hd) hb]

end OnlineMetricMatching.PathAllocation.ReferenceCost
