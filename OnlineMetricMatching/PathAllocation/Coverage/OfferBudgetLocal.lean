module

public import OnlineMetricMatching.PathAllocation.Coverage.OfferBudgetScales
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected cost of the individual menu entries -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfferBudget
open Finset Real
open scoped Classical

open scoped BigOperators

variable {N : ℕ} {a K C H : ℝ} {X Ω A B : Type} [MetricSpace X] [Fintype X]

structure Tape (X Ω A B : Type) (N : ℕ) where
  raw : Ω → Fin N → X → A
  refined : Ω → Fin N → X → B

variable (t : Tape X Ω A B N) (x : X)

def splitAt (i : Fin N) (s : ℝ) (w : Ω) :=
  mark (1 < count (t.refined w i) x s)

def rawLog (j : Fin N) (s : ℝ) (w : Ω) :=
  log (count (t.raw w j) x s)

/-- Inputs at one fixed site. Only the raw function at j and a coarser
split indicator at i need factorization. -/
structure Estimates [Fintype Ω] (K C : ℝ) : Prop where
  refined : ∀ s : ℝ, 0 < s →
    (𝔼 w, ∑ i, level i * (splitAt t x i s w + log (count (t.refined w i) x s))) ≤ C*K*s
  raw : ∀ j s, 0 < s → s ≤ level j / 8 →
    (𝔼 w, rawLog t x j s w) ≤ 8*(s / level j)*log (pop x (level j) / pop x (level j / 8))
  independent : ∀ j i, j < i → ∀ H : ℝ, 0 < H → H < level j / 64 →
    (𝔼 w, rawLog t x j (8*H) w * splitAt t x i (2*H) w) =
      (𝔼 w, rawLog t x j (8*H) w) * (𝔼 w, splitAt t x i (2*H) w)

def nearCost (K a : ℝ) (j : Fin N) (w : Ω) :=
  nearWeight a (level j) * nearBudget (t.raw w j) K (level j) a x

def farCost (a : ℝ) (j i : Fin N) (H : ℝ) (w : Ω) :=
  farWeight a H * (level j * bits (count (t.raw w j) x (8*H))) * splitAt t x i (2*H) w

theorem split_bounds (i : Fin N) (s : ℝ) (w : Ω) :
    0 ≤ splitAt t x i s w ∧ splitAt t x i s w ≤ 1 := by
  unfold splitAt mark
  split <;> norm_num

theorem bits_le {u : ℝ} (hu : 1 ≤ u) : bits u ≤ 1 + 2*log u := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at e
    linarith
  have h' : log u / log 2 ≤ 2*log u := by
    rw [div_le_iff₀ (by linarith : 0 < log 2)]
    nlinarith [log_nonneg hu]
  unfold bits
  linarith [Int.ceil_lt_add_one (log u / log 2)]

/-- An integer count either has zero coding loss or costs at least ln 2.
In particular no additive ceiling term is charged per radius. -/
theorem count_bits (f : X → A) {s : ℝ} (hs : 0 ≤ s) :
    bits (count f x s) ≤ 4 * log (count f x s) := by
  have hn := count_one f x hs
  rcases hn.eq_or_lt with he | he
  · rw [← he]; simp [bits]
  have htwo : 2 ≤ count f x s := by
    unfold count at he ⊢
    exact_mod_cast Nat.succ_le_of_lt (show 1 < ((ball x s).image f).card by exact_mod_cast he)
  have h := log_le_log (by norm_num : (0:ℝ) < 2) htwo
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at e
  linarith [bits_le hn]

variable [Fintype Ω] [Nonempty Ω] {t x}

omit [Nonempty Ω] in
theorem Estimates.split (b : Estimates t x K C) (i : Fin N) {s : ℝ} (hs : 0 < s) :
    level i * (𝔼 w, splitAt t x i s w) ≤ C*K*s := by
  rw [mul_expect]
  refine le_trans (expect_le_expect fun w _ => ?_) (b.refined s hs)
  have h (j : Fin N) := log_nonneg (count_one (t.refined w j) x hs.le)
  refine le_trans ?_ (single_le_sum (f := fun j =>
    level j * (splitAt t x j s w + log (count (t.refined w j) x s)))
    (fun j _ => mul_nonneg (level_pos j).le
      (add_nonneg (split_bounds t x j s w).1 (h j))) (mem_univ i))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h i)) (level_pos i).le

omit [Nonempty Ω] in
theorem Estimates.log_le (b : Estimates t x K C) (j : Fin N) {s : ℝ}
    (hs : 0 < s) (hu : s ≤ level j / 8) :
    (𝔼 w, rawLog t x j s w) ≤ 8*(s / level j)*window x (level j) :=
  (b.raw j s hs hu).trans (mul_le_mul_of_nonneg_left (narrow_le x (level_pos j))
    (by have := level_pos j; positivity))

def nearBound (K a : ℝ) (x : X) (q : ℝ) :=
  512*a*(2 + 6*window x q) + 4*K*(if q ≤ 256*a then q else 0)

theorem Estimates.near_le (b : Estimates t x K C) (j : Fin N) (ha : 0 < a) (hk : 0 ≤ K) :
    (𝔼 w, nearCost t x K a j w) ≤ nearBound K a x (level j) := by
  have hq := level_pos j
  have hn := window_nn x hq
  by_cases h : a < level j / 256
  · have hlarge : ¬level j ≤ 256*a := by linarith
    have hu : 1 ≤ pop x (512*level j) / pop x (level j/512) :=
      (one_le_div (lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity)))).mpr
        (pop_mono x (by linarith))
    let f w := 512*a*((2 + 2*window x (level j)) + 4*rawLog t x j (level j/8) w)
    have he (w) : nearCost t x K a j w ≤ f w := by
      have hc := count_one (t.raw w j) x (show 0 ≤ level j/8 by positivity)
      have hp := (log_nonneg hu).trans (log_bits hu)
      have hb := (log_nonneg hc).trans (log_bits hc)
      unfold nearCost nearBudget nearWeight
      rw [ite_eq_left h]
      refine (mul_le_mul_of_nonneg_right (min_le_right ..)
        (mul_nonneg hq.le (by linarith))).trans ?_
      rw [← mul_assoc, div_mul_cancel₀ _ hq.ne']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold rawLog window
      linarith [bits_le hu, count_bits x (t.raw w j) (show 0 ≤ level j/8 by positivity)]
    refine (expect_le_expect (s := univ) (fun w _ => he w)).trans ?_
    have hh := b.log_le j (show 0 < level j/8 by positivity) le_rfl
    rw [show 8*(level j/8 / level j) = 1 by field_simp, one_mul] at hh
    unfold f nearBound
    rw [ite_eq_right hlarge, mul_zero, add_zero, ← mul_expect, expect_add_distrib,
      Fintype.expect_const, ← mul_expect]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hl : level j ≤ 256*a := by linarith
  unfold nearCost nearBudget nearBound
  simp only [ite_eq_right h, ite_eq_left hl, Fintype.expect_const]
  exact (mul_le_of_le_one_left (by positivity) (min_le_left ..)).trans
    (le_add_of_nonneg_left (by positivity))

omit [Nonempty Ω] in
theorem Estimates.far_le (b : Estimates t x K C) {i j : Fin N} (hji : j < i)
    (ha : 0 < a) (hh : 0 < H) (hu : H < level j / 64) :
    (𝔼 w, farCost t x a j i H w) ≤
      1024*a*window x (level j) * (𝔼 w, splitAt t x i (2*H) w) := by
  have hq := level_pos j
  have hs : 0 < 8*H := by positivity
  let d := (4*a/H) * level j * 4
  have hd : 0 ≤ d := by unfold d; positivity
  have he (w) : farCost t x a j i H w ≤
      d * (rawLog t x j (8*H) w * splitAt t x i (2*H) w) := by
    have hn := (log_nonneg (count_one (t.raw w j) x hs.le)).trans
      (log_bits (count_one _ _ hs.le))
    unfold farCost farWeight
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right ..) (mul_nonneg hq.le hn))
      (split_bounds t x i _ _).1).trans ?_
    unfold d rawLog
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [← mul_assoc 4]
    exact mul_le_mul_of_nonneg_right (count_bits x (t.raw w j) hs.le)
      (split_bounds t x i _ _).1
  refine (expect_le_expect (s := univ) (fun w _ => he w)).trans ?_
  rw [← mul_expect, b.independent j i hji H hh hu, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun w _ => (split_bounds t x i _ w).1)
  refine (mul_le_mul_of_nonneg_left (b.log_le j hs (by linarith)) hd).trans_eq ?_
  unfold d
  field_simp
  ring

omit [Fintype Ω] [Nonempty Ω] in
theorem near_nonneg (j : Fin N) (ha : 0 < a) (hk : 0 ≤ K) (w : Ω) :
    0 ≤ nearCost t x K a j w := by
  have hq := level_pos j
  have hu : 1 ≤ pop x (512*level j) / pop x (level j/512) :=
    (one_le_div (lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity)))).mpr
      (pop_mono x (by linarith))
  have hc := count_one (t.raw w j) x (show 0 ≤ level j/8 by positivity)
  have h₁ := (log_nonneg hu).trans (log_bits hu)
  have h₂ := (log_nonneg hc).trans (log_bits hc)
  unfold nearCost nearWeight nearBudget
  split <;> positivity

omit [Fintype Ω] [Nonempty Ω] in
theorem far_nonneg (j i : Fin N) (ha : 0 < a) (hh : 0 < H) (w : Ω) :
    0 ≤ farCost t x a j i H w := by
  have hq := level_pos j
  have hc := count_one (t.raw w j) x (show 0 ≤ 8*H by positivity)
  have hn := (log_nonneg hc).trans (log_bits hc)
  have hs := (split_bounds t x i (2*H) w).1
  unfold farCost farWeight
  positivity

end OnlineMetricMatching.PathAllocation.OfferBudget
