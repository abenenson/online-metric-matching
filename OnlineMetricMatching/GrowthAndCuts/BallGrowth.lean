module

public import OnlineMetricMatching.GrowthAndCuts.SharedThreshold
public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Rounded ball growth and the dyadic period

Rounding logarithms to integers preserves monotonicity under inclusion.
The shared radius comparison therefore works at both ends of the growth
window. The dyadic period bounds are stated in terms of the new K and
compared explicitly with the scale used by the reduction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]
variable {k b i j r c l : ℕ} {x y : X} {u : ℝ} {σ : Offset k}


open Scales (log2_pos ball_one)

lemma bits_mono {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : bits a ≤ bits b :=
  Nat.ceil_le_ceil (div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast ha : (0:ℝ) < a) (by exact_mod_cast h)) log2_pos.le)

lemma log_le_bits (k : ℕ) : log k ≤ bits k * log 2 :=
  (div_le_iff₀ log2_pos).mp (Nat.le_ceil _)

lemma bits_upper (hk : 1 ≤ k) : (bits k : ℝ) < log k / log 2 + 1 :=
  Nat.ceil_lt_add_one (div_nonneg (Scales.log_k hk) log2_pos.le)

lemma K_ge (k : ℕ) : 10 ≤ K k := le_add_of_nonneg_right (Nat.cast_nonneg _)
lemma K_pos (k : ℕ) : 0 < K k := by linarith [K_ge k]

lemma K_lower (k : ℕ) : Scales.K k ≤ K k := by
  unfold K Scales.K
  linarith [log_le_bits k,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (bits k))
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] : log 2 ≤ 1)]

lemma K_upper (hk : 1 ≤ k) : K k ≤ 2 * Scales.K k := by
  have he : log k / log 2 ≤ 2 * log k := by
    rw [div_le_iff₀ log2_pos]
    nlinarith [log_two_gt_d9,Scales.log_k hk]
  unfold K Scales.K
  linarith [bits_upper hk]

lemma R_pos (j : ℕ) : 0 < R j := by unfold R; positivity
lemma period_pos (k : ℕ) : 0 < period k := by unfold period; positivity
lemma m_pow (k : ℕ) : m k = 2 ^ ell k := by simp [m,period]
lemma m_ge (k : ℕ) : 1 ≤ m k := by rw [m_pow]; exact one_le_pow₀ (by norm_num)
lemma m_pos (k : ℕ) : 0 < m k := zero_lt_one.trans_le (m_ge k)
lemma q_pow (k : ℕ) : (2:ℝ)^q k = m k^3 := by rw [q,m_pow,mul_comm,pow_mul]

lemma cube (k : ℕ) : K k ≤ m k ^ 3 ∧ m k ^ 3 < 8 * K k := by
  have hp := K_pos k
  have ht := log2_pos
  have hn := div_nonneg (div_nonneg (log_nonneg (by linarith [K_ge k] : 1 ≤ K k)) ht.le)
    (by norm_num : (0:ℝ) ≤ 3)
  have hl : log (K k) / log 2 / 3 ≤ ell k := Nat.le_ceil _
  have hu : (ell k : ℝ) < log (K k) / log 2 / 3 + 1 := Nat.ceil_lt_add_one hn
  rw [m_pow, ← log_le_log_iff hp (by positivity),
    ← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by norm_num) hp.ne', show log 8 = 3 * log 2 by
      convert log_pow (2:ℝ) 3 using 1; norm_num]
  norm_num
  constructor
  · linarith [(div_le_iff₀ ht).mp (show log (K k) / log 2 ≤ ell k * (3:ℝ) by linarith)]
  linarith [(lt_div_iff₀ ht).mp (show ((ell k : ℝ)-1)*3 < log (K k) / log 2 by linarith)]

lemma q_bound (k : ℕ) : (q k : ℝ) ≤ 3 * (1 + log (K k)) := by
  have ht := log2_pos
  have hp := log_nonneg (by linarith [K_ge k] : 1 ≤ K k)
  have hu : (ell k : ℝ) < log (K k) / log 2 / 3 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hh : log (K k) / log 2 ≤ 2 * log (K k) := by
    rw [div_le_iff₀ ht]
    nlinarith [log_two_gt_d9]
  unfold q
  push_cast
  linarith

lemma L_bound (hk : 1 ≤ k) : (L k : ℝ) ≤ 4 * K k := by
  have h := K_lower k
  unfold Scales.K at h
  linarith [Scales.L_bound hk]

lemma M_bounds (hk : Space k X) (i : ℤ) (x : X) :
    i ≤ M i x ∧ M i x ≤ (i : ℝ) + bits k := by
  have hc := (card_le_univ (ball i x)).trans hk.size
  have h : 1 ≤ (ball i x).card := by exact_mod_cast ball_one i x
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),
    add_le_add le_rfl (Nat.cast_le.mpr (bits_mono h hc))⟩

lemma M_le {i j : ℤ} (h : i ≤ j) (hd : dist x y + 2 ^ i ≤ (2 : ℝ) ^ j) :
    M i x ≤ M j y := by
  have hs : ball i x ⊆ ball j y := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(dist_triangle_left y v x).trans
      (by linarith [(mem_filter.mp hv).2])⟩
  exact add_le_add (by exact_mod_cast h) (Nat.cast_le.mpr
    (bits_mono (by exact_mod_cast ball_one i x) (card_le_card hs)))

lemma G_shift (hd : dist x y ≤ R j / 256) : G 6 j y ≤ G 7 j x := by
  unfold G
  unfold R at hd
  have hp : 0 < (2:ℝ)^j := by positivity
  apply sub_le_sub (M_le (by omega) ?_) (M_le (by omega) ?_)
  · rw [dist_comm]
    simp only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
    norm_num
    linarith
  simp only [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  norm_num
  linarith

lemma G_lower (t j : ℕ) (x : X) : 2 * (t:ℝ) ≤ G t j x := by
  have hs : ball ((j:ℤ)-t) x ⊆ ball ((j:ℤ)+t) x := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans
      (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr (bits_mono (by
    exact_mod_cast ball_one ((j:ℤ)-t) x) (card_le_card hs))
  unfold G M
  push_cast
  linarith

lemma G_upper (hk : Space k X) (t j : ℕ) (x : X) :
    G t j x ≤ 2 * (t:ℝ) + bits k := by
  have h := sub_le_sub (M_bounds hk ((j:ℤ)+t) x).2 (M_bounds hk ((j:ℤ)-t) x).1
  push_cast at h
  unfold G
  linarith

lemma G_sum (hk : Space k X) (t : ℕ) (ht : t ≤ 7) (x : X) :
    (∑ j ∈ levels k, G t j x) ≤ 70 * K k := by
  let f (i : ℕ) := M ((i:ℤ) - t) x
  have he (j : ℕ) : G t j x = ∑ d ∈ range (2*t), (f (j+(d+1)) - f (j+d)) := by
    rw [sum_range_sub (fun d ↦ f (j+d))]
    unfold G f
    rw [Nat.add_zero,show ((↑(j+2*t):ℤ)-t) = j+(t:ℤ) by omega]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _d ∈ range (2*t), 5 * K k := by
      refine sum_le_sum fun d _ ↦ ?_
      unfold levels
      simp_rw [← Nat.add_assoc,Nat.add_right_comm _ d 1]
      rw [sum_range_sub (fun i ↦ f (i+d))]
      unfold f
      apply le_trans (sub_le_sub (M_bounds hk _ x).2 (M_bounds hk _ x).1)
      push_cast
      have := L_bound hk.positive
      unfold K at *
      linarith
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      nlinarith [show (t:ℝ) ≤ 7 by exact_mod_cast ht,K_pos k]

end OnlineMetricMatching.SegmentGuides
