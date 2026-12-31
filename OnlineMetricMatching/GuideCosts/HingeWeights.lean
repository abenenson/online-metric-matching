module

public import OnlineMetricMatching.GuideCosts.ProtectingIntervals

/-!
# Finite range of the price hinges

The window coefficients have sum at most two. Hence the largest price
weight times the period is bounded by eight times the sixth power of the
period. This supplies a common finite truncation and a Lipschitz bound
for the sum of positive parts.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}

variable {x y : X}


def hingeCount (k : ℕ) := 2 * q k + 4

lemma w_upper (u : ℝ) (σ : Offset k) (r j : ℕ) (x : X) :
    w k u σ r j x ≤ 4 * m k ^ 2 := by
  have hm := m_ge k
  have hp := m_pos k
  have he : ∑ c ∈ window k j, R c / R j * I k u σ r c x ≤ 2 := by
    apply le_trans _ (window_sum k j)
    exact sum_le_sum fun c _ ↦ mul_le_of_le_one_right
      (div_nonneg (R_pos c).le (R_pos j).le) (Scales.ind_le _)
  have hi : m k * ind (ordinal k u σ j x = r) ≤ m k :=
    mul_le_of_le_one_right hp.le (Scales.ind_le _)
  unfold w
  nlinarith [inv_le_one_of_one_le₀ hm,mul_le_mul_of_nonneg_left he (sq_nonneg (m k))]

lemma p_lower (u : ℝ) (σ : Offset k) (r j : ℕ) (x : X) :
    (m k)⁻¹ ≤ p k u σ r j x :=
  (w_lower ..).trans (le_mul_of_one_le_left (w_pos ..).le (a_ge ..))

lemma p_pos (u : ℝ) (σ : Offset k) (r j : ℕ) (x : X) : 0 < p k u σ r j x :=
  mul_pos (a_pos ..) (w_pos ..)

lemma p_upper (hk : Space k X) (u : ℝ) (σ : Offset k) (r j : ℕ) (x : X) :
    p k u σ r j x < R (hingeCount k) / m k := by
  have hm := m_pos k
  rw [lt_div_iff₀ hm,hingeCount,R,pow_add,mul_comm 2 (q k),pow_mul,q_pow]
  have ha : a k u j x ≤ 2 * m k ^ 3 :=
    (a_bound hk u j x).trans (by linarith [(cube k).1])
  have h := mul_le_mul ha (w_upper u σ r j x) (w_pos ..).le (by positivity)
  unfold p
  linarith [mul_le_mul_of_nonneg_right h hm.le,pow_pos hm 6]

lemma phi_truncate {v : ℝ} (h : v ≤ R j / m k) :
    Phi k v = ∑ t ∈ range j, max 0 (v - R t / m k) := by
  refine tsum_eq_sum fun t ht ↦ ?_
  have hh := h.trans (div_le_div_of_nonneg_right
    (R_mono.monotone (not_lt.mp (mt mem_range.mpr ht))) (m_pos k).le)
  exact max_eq_left (sub_nonpos.mpr hh)

lemma phi_nn (k : ℕ) (v : ℝ) : 0 ≤ Phi k v :=
  tsum_nonneg fun _ ↦ le_max_left _ _

lemma phi_lip (hk : Space k X) (u : ℝ) (σ : Offset k) (r j : ℕ) (x y : X) :
    |Phi k (p k u σ r j x) - Phi k (p k u σ r j y)| ≤
      hingeCount k * |p k u σ r j x - p k u σ r j y| := by
  rw [phi_truncate (p_upper hk u σ r j x).le,phi_truncate (p_upper hk u σ r j y).le,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _t ∈ range (hingeCount k), |p k u σ r j x - p k u σ r j y| := by
      refine sum_le_sum fun t _ ↦ ?_
      rw [max_comm 0,max_comm 0]
      apply le_trans (abs_max_sub_max_le_abs _ _ _)
      rw [sub_sub_sub_cancel_right]
    _ = _ := by simp

theorem price_and_guideDist_eq (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ) :
    GuidePriceFormulas k u σ N r := ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end OnlineMetricMatching.SegmentGuides
