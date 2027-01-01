module

public import OnlineMetricMatching.PathAllocation.Coverage.OfferBudgetLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total expected budget for one distance bin

Each pair of scales occurs once. The sum keeps the actual budget and
split tests. Its bound is independent of any later choice of paths.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfferBudget
open Finset Real
open scoped Classical

open scoped BigOperators

variable {N J L k : ℕ} {K a C : ℝ} {X Ω A B : Type} [MetricSpace X] [Fintype X]
variable (t : Tape X Ω A B N) (x : X) (T : Finset ℕ)

/-- Second kind and all third-kind radii for one finer scale j below i.
The refined split indicator is part of farCost. -/
def entry (K a : ℝ) (j i : Fin N) (w : Ω) :=
  (if level i ≤ nearBudget (t.raw w j) K (level j) a x then nearCost t x K a j w else 0) +
    ∑ h ∈ radii T a (level j),
      if level i ≤ level j * bits (count (t.raw w j) x (8*dyad h)) then
        farCost t x a j i (dyad h) w else 0

/-- F for a fixed x and a. T lists the exponents of the allowed dyadic radii.
In particular a parameter that serves several cells is only counted once. -/
def F (J : ℕ) (K a : ℝ) (w : Ω) :=
  ∑ i, ∑ j ∈ below J i, entry t x T K a j i w

theorem F_nonneg (ha : 0 < a) (hk : 0 ≤ K) (w : Ω) : 0 ≤ F t x T J K a w := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  apply add_nonneg
  · split
    · exact near_nonneg j ha hk w
    exact le_rfl
  apply sum_nonneg
  intro h _
  split
  · exact far_nonneg j i ha (dyad_pos h) w
  exact le_rfl

theorem F_by_finer (J : ℕ) (K a : ℝ) (w : Ω) :
    F t x T J K a w = ∑ j, ∑ i ∈ above J j, entry t x T K a j i w := by
  simp only [F, below, above, sum_filter]
  rw [sum_comm]

/-- A single upper envelope independent of the coarse index i. -/
def envelope (K C a : ℝ) (L : ℕ) (x : X) (q : ℝ) :=
  nearBound K a x q + 1024*a*window x q*(4*C + L)

variable {t x T}

theorem envelope_nn (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ C) (i : Fin N) :
    0 ≤ envelope K C a L x (level i) := by
  have hq := level_pos i
  have hn := window_nn x hq
  unfold envelope nearBound
  split <;> positivity

theorem sum_envelope (x : X) (N : ℕ) (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hn : Fintype.card X ≤ k) (hlog : log k ≤ K) (hN : (N : ℝ) ≤ 2*K) :
    ∑ j : Fin N, envelope K C a L x (level j) ≤
      (31744 + 9216*(4*C + L))*K*a := by
  have hw := overlap x N hn hlog
  have hg := large_sum N ha
  simp only [envelope, nearBound, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hz : 0 ≤ 4*C + (L:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hN ha.le, mul_le_mul_of_nonneg_right hw ha.le,
    mul_le_mul_of_nonneg_left hg hk, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw ha.le) hz]

variable [Fintype Ω] [Nonempty Ω]

theorem Estimates.entry_le (b : Estimates t x K C) {i j : Fin N} (hji : j < i)
    (ha : 0 < a) (hc : 0 ≤ C) (hk : 0 ≤ K) (hl : K ≤ dyad L) (T : Finset ℕ) :
    (𝔼 w, entry t x T K a j i w) ≤ envelope K C a L x (level j) := by
  unfold entry envelope
  rw [expect_add_distrib, expect_sum_comm]
  apply add_le_add
  · refine le_trans (expect_le_expect fun w _ => ?_) (b.near_le j ha hk)
    split
    · exact le_rfl
    exact near_nonneg j ha hk w
  let p (h : ℕ) := 𝔼 w, splitAt t x i (2*dyad h) w
  have hs (h) (he : h ∈ radii T a (level j)) : dyad h < level i := by
    linarith [(mem_filter.mp he).2.2, level_gap hji, level_pos j]
  have hsum := split_sum i _ hs p
    (fun h _ => expect_le univ_nonempty fun w _ => (split_bounds t x i _ w).2)
    (fun h _ => b.split i (mul_pos (by norm_num) (dyad_pos h))) hc hk hl
  refine le_trans (sum_le_sum (g := fun h => 1024*a*window x (level j) * p h)
    (fun h hh => ?_)) ?_
  · refine le_trans (expect_le_expect fun w _ => ?_)
      (b.far_le hji ha (dyad_pos h) (mem_filter.mp hh).2.2)
    split
    · exact le_rfl
    exact far_nonneg j i ha (dyad_pos h) w
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (by positivity) (window_nn x (level_pos j)))

/-- Estimate with the depth, height and split constants still visible. -/
theorem Estimates.total (b : Estimates t x K C) (T : Finset ℕ) (J : ℕ)
    (ha : 0 < a) (hc : 0 ≤ C) (hk : 0 ≤ K) (hl : K ≤ dyad L)
    (hn : Fintype.card X ≤ k) (hlog : log k ≤ K) (hN : (N : ℝ) ≤ 2*K) :
    (𝔼 w, F t x T J K a w) ≤ J * ((31744 + 9216*(4*C + L))*K*a) := by
  simp_rw [F_by_finer, expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_envelope (L := L) x N ha hk hc hn hlog hN)
    (Nat.cast_nonneg J))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  refine (sum_le_sum (g := fun _ => envelope K C a L x (level j)) fun i hi =>
    b.entry_le (mem_filter.mp hi).2.1 ha hc hk hl T).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_above j)) (envelope_nn ha hk hc j)

/-- The combined bound for every positive bin endpoint. -/
theorem expected_budget (b : Estimates t x K C) (T : Finset ℕ)
    (ha : 0 < a) (hc : 1 ≤ C) (hk : 0 ≤ K) (hl : K ≤ dyad L)
    (hn : Fintype.card X ≤ k) (hlog : log k ≤ K) (hN : (N : ℝ) ≤ 2*K)
    (hL : 1 ≤ L) (hJ : J ≤ 2*L) :
    (𝔼 w, F t x T J K a w) ≤ 160000*C*K*L^2*a := by
  have hp : 0 ≤ C := by linarith
  have hℓ : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine (b.total T J ha hp hk hl hn hlog hN).trans ?_
  have hj : (J:ℝ) ≤ 2*L := by exact_mod_cast hJ
  have h : 31744 + 9216*(4*C + L) ≤ 80000*C*L := by
    nlinarith [mul_le_mul_of_nonneg_left hℓ hp, mul_le_mul_of_nonneg_right hc
      (Nat.cast_nonneg (α := ℝ) L)]
  refine (mul_le_mul hj (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hk) ha.le) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- For the stated mesh, every level strictly below the last is below
2k². This single stopping condition bounds the number of powers of four. -/
theorem height (N : ℕ) (hk : 1 ≤ (k:ℝ))
    (stop : ∀ i : Fin N, i.val + 1 < N → level i < 2*(k:ℝ)^2) :
    (N:ℝ) ≤ 2*(10 + bits k) := by
  have hn := (log_nonneg hk).trans (log_bits hk)
  by_cases h : N < 2
  · have he : (N:ℝ) < 2 := by exact_mod_cast h
    linarith
  let i : Fin N := ⟨N-2, by omega⟩
  have he : i.val + 2 = N := by dsimp [i]; omega
  have he' : (i.val:ℝ) + 2 = N := by exact_mod_cast he
  have hl := log_le_log (level_pos i) (stop i (by omega)).le
  have kp : 0 < (k:ℝ) := by linarith
  rw [level, log_pow, log_mul (by norm_num) (by positivity), log_pow] at hl
  have hl₂ : 1/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at e
    linarith
  have heq : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have hl₄ : 1 ≤ log 4 := by linarith
  norm_num at hl
  linarith [mul_le_mul_of_nonneg_left hl₄ (Nat.cast_nonneg (α := ℝ) i.val),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), log_bits hk]

/-- Specialization to the prescribed upward roundings of K, L and J.
Any finite list of dyadic exponents is allowed. -/
theorem expected_budget_ceil (T : Finset ℕ) (ha : 0 < a) (hc : 1 ≤ C)
    (hn : Fintype.card X ≤ k) (stop : ∀ i : Fin N, i.val + 1 < N → level i < 2*(k:ℝ)^2)
    (hK : K = 10 + bits k) (hL : L = 1 + ⌈log K / log 2⌉₊)
    (hJ : J = ⌈3 * log K / log 4⌉₊) (b : Estimates t x K C) :
    (𝔼 w, F t x T J K a w) ≤ 160000*C*K*L^2*a := by
  have hx : Nonempty X := ⟨x⟩
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (Fintype.card_pos (α := X)).trans_le hn
  have hlog := log_bits hk
  have hkp : 1 ≤ K := by linarith [log_nonneg hk]
  have hl : log K / log 2 ≤ (L:ℝ) := by
    rw [hL, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (log K / log 2)]
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hdy : K ≤ dyad L := by
    apply (log_le_log_iff (by linarith : 0 < K) (dyad_pos L)).mp
    rw [dyad, log_pow]
    exact (div_le_iff₀ hp).mp hl
  have hj : J ≤ 2*L := by
    rw [hJ, Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (log_pos (by norm_num))]
    have heq : log 4 = 2*log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
    rw [heq]
    linarith [(div_le_iff₀ hp).mp hl, log_nonneg hkp]
  exact expected_budget b T ha hc (by linarith) hdy hn (by linarith)
    (by rw [hK]; exact height N hk stop) (by omega) hj

/-- Weight at a nonhome cell after the same budget and split tests as F.
The bin event itself is handled by its marginal probability. -/
def menuWeight (t : Tape X Ω A B N) (x : X) (T : Finset ℕ) (J : ℕ)
    (K a : ℝ) (i : Fin N) (w : Ω) :=
  ∑ j ∈ below J i,
    ((if level i ≤ nearBudget (t.raw w j) K (level j) a x then nearWeight a (level j) else 0) +
      ∑ h ∈ radii T a (level j),
        if level i ≤ level j * bits (count (t.raw w j) x (8*dyad h)) then
          farWeight a (dyad h) * splitAt t x i (2*dyad h) w else 0)

omit [Fintype Ω] [Nonempty Ω] in
theorem menuWeight_le (t : Tape X Ω A B N) (x : X) (T : Finset ℕ) (J : ℕ)
    (K : ℝ) (ha : 0 < a) (i : Fin N) (w : Ω) :
    menuWeight t x T J K a i w ≤ 5 * J := by
  refine le_trans ?_ (weight_le T ha i)
  apply sum_le_sum
  intro j _
  apply add_le_add
  · have hq := level_pos j
    split
    · exact le_rfl
    unfold nearWeight
    positivity
  apply sum_le_sum
  intro h _
  have hd := dyad_pos h
  have hw : 0 ≤ farWeight a (dyad h) := by unfold farWeight; positivity
  split
  · exact mul_le_of_le_one_right hw (split_bounds t x i _ _).2
  exact hw

end OnlineMetricMatching.PathAllocation.OfferBudget
