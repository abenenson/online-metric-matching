module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeMark
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Losses for cell names

`home_loss` uses concavity of log at each node of the geometric mixture,
so a singleton ball contributes zero. `away_loss` uses the probability of
one component whenever its ball reaches the destination.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.ReferenceCost

open RowCharge

variable {V : Type*} {s : ℕ → Finset V} {x y : V}

/-- Split and name count in the weighted ball estimate. -/
def score (u : Finset V) : ℝ := (if 1 < u.card then 1 else 0) + log u.card

private lemma card_one {u : Finset V} (hx : x ∈ u) : 1 ≤ (u.card : ℝ) := by
  exact_mod_cast (show 1 ≤ u.card from card_pos.mpr ⟨x,hx⟩)

theorem score_nn {u : Finset V} (hx : x ∈ u) : 0 ≤ score u :=
  add_nonneg (by split <;> simp) (log_nonneg (card_one hx))

private lemma uniform_pos {u : Finset V} (hx : x ∈ u) : 0 < uniform u x := by
  rw [uniform, ite_eq_left hx]
  exact inv_pos.mpr (zero_lt_one.trans_le (card_one hx))

private lemma uniform_le {u : Finset V} (hx : x ∈ u) : loss (uniform u x) ≤ score u := by
  rw [loss, uniform, ite_eq_left hx, log_inv, neg_neg, score]
  exact le_add_of_nonneg_left (by split <;> simp)

private lemma mix {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hp : 0 < p) (hq : 0 < q) :
    loss (a*p + b*q) ≤ a * loss p + b * loss q := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr hq) ha hb hab
  simp only [smul_eq_mul] at h
  unfold loss
  linarith

private lemma geo_home (hx : ∀ j, x ∈ s j) (j n : ℕ) :
    0 < geometric s j n x ∧ loss (geometric s j n x) ≤
      ∑ i ∈ range (n+1), (1/4:ℝ)^i * score (s (j+i)) := by
  induction n generalizing j with
  | zero => simpa [geometric] using And.intro (uniform_pos (hx j)) (uniform_le (hx j))
  | succ n ih =>
    obtain ⟨hp,hl⟩ := ih (j+1)
    rw [geometric]
    have hu := uniform_pos (hx j)
    refine ⟨by positivity, (mix (by norm_num) (by norm_num) (by norm_num) hu hp).trans ?_⟩
    rw [sum_range_succ']
    rw [pow_zero, one_mul, add_zero]
    have he : (∑ i ∈ range (n+1), (1/4:ℝ)^(i+1) * score (s (j+(i+1)))) =
        1/4 * ∑ i ∈ range (n+1), (1/4:ℝ)^i * score (s (j+1+i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', mul_assoc, show j+(i+1) = j+1+i by omega]
    rw [he]
    linarith [score_nn (hx j), uniform_le (hx j)]

/-- A home name has no additive penalty at an unsplit radius. -/
theorem home_loss (hx : ∀ j, x ∈ s j) (n : ℕ) :
    loss (referenceLaw s n x) ≤ ∑ i ∈ range (n+1), (1/4:ℝ)^i * score (s i) := by
  obtain ⟨hp,hl⟩ := geo_home hx 0 n
  simp only [zero_add] at hl
  have hu := single_le_sum (f := fun i ↦ (1/4:ℝ)^i * score (s i))
    (fun i _ ↦ mul_nonneg (by positivity) (score_nn (hx i))) (mem_range.mpr (Nat.succ_pos n))
  simp only [pow_zero, one_mul] at hu
  unfold referenceLaw
  apply (mix (by norm_num) (by norm_num) (by norm_num) (uniform_pos (hx 0)) hp).trans
  linarith [uniform_le (hx 0)]

private lemma unif_nn (u : Finset V) (v : V) : 0 ≤ uniform u v := by
  unfold uniform
  split <;> positivity

private lemma geo_nn (s : ℕ → Finset V) (j n : ℕ) (v : V) : 0 ≤ geometric s j n v := by
  induction n generalizing j with
  | zero => exact unif_nn _ _
  | succ n ih =>
    rw [geometric]
    exact add_nonneg (mul_nonneg (by norm_num) (unif_nn _ _)) (mul_nonneg (by norm_num) (ih _))

private lemma geo_lower (s : ℕ → Finset V) (v : V) (j n i : ℕ) (hi : i ≤ n) :
    (1/4:ℝ)^i * (3/4 * uniform (s (j+i)) v) ≤ geometric s j n v := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [geometric, pow_zero, one_mul, add_zero]
    linarith [unif_nn (s j) v]
  | succ n ih =>
    rw [geometric]
    cases i with
    | zero =>
      rw [pow_zero, one_mul, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (geo_nn _ _ _ _))
    | succ i =>
      rw [pow_succ', mul_assoc, show j+(i+1) = j+1+i by omega]
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (unif_nn _ _))
        (mul_le_mul_of_nonneg_left (ih (j+1) i (by omega)) (by norm_num))

/-- Lower bound also at the final depth, which retains the entire tail. -/
theorem reference_lower {i n : ℕ} (hi : i ≤ n) (hy : y ∈ s i) :
    (1/4:ℝ)^i * (1/2 * ((s i).card : ℝ)⁻¹) ≤ referenceLaw s n y := by
  have h := geo_lower s y 0 n i hi
  rw [zero_add, uniform, ite_eq_left hy] at h
  unfold referenceLaw
  linarith only [h, unif_nn (s 0) y]

/-- A reached name pays the log count and the logarithm of the mixture weight. -/
theorem away_loss {i n : ℕ} (hi : i ≤ n) (hy : y ∈ s i) :
    loss (referenceLaw s n y) ≤ log (s i).card + 1 + 2 * log ((2:ℝ)^i) := by
  have hc := zero_lt_one.trans_le (card_one hy)
  have h := log_le_log (by positivity) (reference_lower hi hy)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_inv, log_pow, one_div, log_inv, one_div, log_inv,
    show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat] at h
  rw [loss, log_pow]
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

/-- Twice the separating indicator, the contribution to tree distance. -/
def cut (x y : V) : ℝ := if y = x then 0 else 2

/-- Joint bound for one level of tree distance and reference payment. -/
theorem level_cost (hx : ∀ j, x ∈ s j) {i n : ℕ} (hi : i ≤ n) (hy : y ∈ s i) :
    cut x y + 2 * loss (referenceLaw s n y) ≤
      2 * (∑ j ∈ range (n+1), (1/4:ℝ)^j * score (s j)) +
        (4 + 4 * log ((2:ℝ)^i)) * score (s i) := by
  have hl := log_nonneg (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := i))
  unfold cut
  split_ifs with h
  · subst y
    linarith [home_loss hx n,
      mul_nonneg (show 0 ≤ 4 + 4 * log ((2:ℝ)^i) by positivity) (score_nn (hx i))]
  have hs := one_lt_card.mpr ⟨y,hy,x,hx i,h⟩
  have hn : 0 ≤ ∑ j ∈ range (n+1), (1/4:ℝ)^j * score (s j) :=
    sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (score_nn (hx j))
  have he : score (s i) = 1 + log (s i).card := by rw [score, ite_eq_left hs]
  rw [he]
  have hc := log_nonneg (card_one hy)
  linarith [away_loss hi hy, mul_nonneg hl hc]

end OnlineMetricMatching.PathAllocation.ReferenceCost
