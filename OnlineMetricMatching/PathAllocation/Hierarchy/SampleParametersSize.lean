module

public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTreeBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Integer realizations and size bounds for the sampled tree -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleParameters

open SampleTree Real

/-- The three integer parameters can be computed using only ceiling logarithms. -/
def natK (k : ℕ) := 10 + Nat.clog 2 k
def natL (k : ℕ) := 1 + Nat.clog 2 (natK k)
def natDepth (k : ℕ) := Nat.clog 4 (natK k ^ 3)

def M (k : ℕ) : ℝ := (exponents k).card

theorem bits_nat (k : ℕ) : bits k = (Nat.clog 2 k : ℝ) := by
  have h := ceil_logb_natCast (b := 2) (Nat.cast_nonneg (α := ℝ) k)
  rw [Int.clog_natCast, logb, Nat.cast_ofNat] at h
  rw [bits, h, Int.cast_natCast]

theorem K_eq (k : ℕ) : K k = (natK k : ℝ) := by
  simp [K, natK, bits_nat]

theorem L_eq (k : ℕ) : L k = natL k := by
  unfold natL L
  rw [K_eq, ← natCeil_logb_natCast, logb, Nat.cast_ofNat]

theorem depth_eq (k : ℕ) : depth k = natDepth k := by
  unfold natDepth depth
  rw [K_eq, ← natCeil_logb_natCast, logb, Nat.cast_pow, log_pow]
  norm_num

theorem L_bits (k : ℕ) : (L k : ℝ) = 1 + bits (K k) := by
  rw [L_eq, K_eq, bits_nat, natL, Nat.cast_add, Nat.cast_one]

theorem K_lower (k : ℕ) : 10 ≤ K k := by
  rw [K, bits_nat]
  simp

theorem depth_le (k : ℕ) : depth k ≤ 2 * L k := by
  rw [depth_eq, L_eq, natDepth, natL]
  apply Nat.clog_le_of_le_pow
  calc
    natK k ^ 3 ≤ (2 ^ Nat.clog 2 (natK k)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ ≤ 4 ^ (2 * (1 + Nat.clog 2 (natK k))) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_pos (k : ℕ) : 0 < depth k := by
  rw [depth_eq, natDepth]
  exact Nat.clog_pos (by decide) (one_lt_pow₀ (by unfold natK; omega) (by decide))

theorem top_le (k : ℕ) : top k ≤ 4 + Nat.clog 2 k * 12 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem topLevel_le {k : ℕ} (hk : 0 < k) : topLevel k ≤ top k := by
  refine (Nat.clog_anti_left (by decide : 1 < 2) (by decide : 2 ≤ 4)).trans ?_
  exact Nat.clog_mono_right _ (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right hk (by decide : 2 ≤ 12)))

theorem M_eq (k : ℕ) : M k = (top k : ℝ) + 1 := by
  simp [M, exponents]

theorem M_lower (k : ℕ) : 1 ≤ M k := by
  rw [M_eq]
  simp

theorem M_upper (k : ℕ) : M k ≤ 12 * K k := by
  rw [M_eq, K, bits_nat]
  have h : (top k : ℝ) ≤ 4 + (Nat.clog 2 k : ℝ) * 12 := by exact_mod_cast top_le k
  linarith

theorem log_M (k : ℕ) : log (M k) ≤ 10 + L k := by
  have hK : 1 ≤ K k := by linarith [K_lower k]
  have hp := zero_lt_one.trans_le hK
  refine (log_le_log (zero_lt_one.trans_le (M_lower k)) (M_upper k)).trans ?_
  rw [log_mul (by norm_num) hp.ne', L_bits]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12), log_bits hK]

/-- Applies in particular to the dyadic image used for the cell radii. -/
theorem image_log {α : Type*} [DecidableEq α] (k : ℕ) (f : ℕ → α) :
    0 < ((exponents k).image f).card ∧
    log ((exponents k).image f).card ≤ log (M k) := by
  have h : (exponents k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hp := (h.image f).card_pos
  exact ⟨hp, log_le_log (by exact_mod_cast hp) (Nat.cast_le.mpr Finset.card_image_le)⟩

theorem log_card {X : Type*} [Fintype X] {k : ℕ} (h : Fintype.card X ≤ k) :
    log (Fintype.card X) ≤ (4 : ℝ) ^ depth k := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with hz | hp
  · rw [hz, Nat.cast_zero, log_zero]
    positivity
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast hp.trans_le h
  calc
    _ ≤ log k := log_le_log (by positivity) (by exact_mod_cast h)
    _ ≤ K k := by unfold K; linarith [log_bits hk]
    _ ≤ K k ^ 3 := le_self_pow₀ (by linarith [K_lower k]) (by decide)
    _ ≤ _ := by
      rw [depth_eq, K_eq, natDepth]
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) (natK k ^ 3)

private theorem rounded_power {b n : ℕ} (hb : 1 < b) (hn : 1 < n) :
    b ^ Nat.clog b n ≤ b * n := by
  have h := Nat.pow_pred_clog_lt_self b hn
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos hb hn), pow_succ', Nat.mul_le_mul_left_iff
    (by omega : 0 < b)]
  exact h.le

/-- Integer bounds on the largest powers needed when enumerating the scales. -/
structure Powers (k : ℕ) : Prop where
  height : 2 ^ L k ≤ 4 * natK k
  depth : 4 ^ SampleTree.depth k ≤ 4 * natK k ^ 3
  radii : 2 ^ top k ≤ 32 * k ^ 12
  levels : 4 ^ topLevel k ≤ 8 * k ^ 2

theorem powers {k : ℕ} (hk : 0 < k) : Powers k := by
  have hn : 1 < natK k := by unfold natK; omega
  refine ⟨?_, ?_, ?_, (topLevel_bounds hk).2⟩
  · rw [L_eq, natL, add_comm, pow_succ]
    have := rounded_power (by decide : 1 < 2) hn
    omega
  · rw [depth_eq, natDepth]
    exact rounded_power (by decide) (one_lt_pow₀ hn (by decide))
  · have h : 1 < 16 * k^12 := by
      have : 0 < k^12 := by positivity
      omega
    unfold top
    have := rounded_power (by decide : 1 < 2) h
    omega

/-- Growth bounds use the natural logarithm of the number of copies. -/
structure Sizes (k : ℕ) : Prop where
  scale : K k ≤ 2 * (10 + log k)
  bins : M k ≤ 24 * (10 + log k)
  height : (L k : ℝ) ≤ 4 * (1 + log (10 + log k))
  levels : (depth k : ℝ) ≤ 8 * (1 + log (10 + log k))
  integer : natK k ≤ 10 + k
  rounds : L k ≤ 1 + natK k
  indices : topLevel k ≤ top k
  mesh : top k ≤ 4 + 12 * k

theorem sizes {k : ℕ} (hk : 0 < k) : Sizes k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h : 1 ≤ 10 + log k := by linarith [log_nonneg hk']
  have hK : K k ≤ 2 * (10 + log k) := by
    unfold K
    linarith [OfferBudget.bits_le hk']
  have hL : (L k : ℝ) ≤ 4 * (1 + log (10 + log k)) := by
    have hlo : 1 ≤ K k := by linarith [K_lower k]
    have hu := log_le_log (zero_lt_one.trans_le hlo) hK
    rw [log_mul (by norm_num) (by linarith : 10 + log k ≠ 0)] at hu
    rw [L_bits]
    linarith [OfferBudget.bits_le hlo, log_nonneg h,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb (n : ℕ) : Nat.clog 2 n ≤ n :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  have hd : (depth k : ℝ) ≤ 2 * L k := by exact_mod_cast depth_le k
  refine ⟨hK, by linarith [M_upper k], hL, by linarith, Nat.add_le_add_left (hb k) _,
    ?_, topLevel_le hk, ?_⟩
  · rw [L_eq, natL]
    exact Nat.add_le_add_left (hb _) _
  · have := top_le k
    have := hb k
    omega

/-- A single lower cutoff for any fixed required size of L. -/
theorem large_L {n k : ℕ} (h : 2 ^ (2 ^ n : ℕ) ≤ k) : n + 1 ≤ L k := by
  have ha := Nat.clog_mono_right 2 h
  rw [Nat.clog_pow _ _ (by decide)] at ha
  have hb := Nat.clog_mono_right 2 (show 2 ^ n ≤ natK k by unfold natK; omega)
  rw [Nat.clog_pow _ _ (by decide)] at hb
  rw [L_eq, natL]
  omega

end OnlineMetricMatching.PathAllocation.SampleParameters
