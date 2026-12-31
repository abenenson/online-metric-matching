module

public import OnlineMetricMatching.GuideCosts.StopVariation
public import OnlineMetricMatching.GuideCosts.AuxiliaryDistance

/-!
# Summing the spatial variation

The full price weights pay for every changed class and for any level
where the segment data can change. The decision to use this estimate
precedes averaging over the residue. At all other levels we use only
the incidence variation, then sum the resulting bounds over the levels.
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

namespace Spatial

lemma price_mean (hk : Space k X) (u : ℝ) (j : ℕ) (x : X) :
    total k (fun s r ↦ p k u s r j x) ≤ 11 * m k * a k u j x := by
  unfold p
  rw [mul,mul_comm (11 * m k)]
  exact mul_le_mul_of_nonneg_left (w_mean hk.positive u j x) (a_pos ..).le

lemma full (hk : Space k X) (u : ℝ) (j : ℕ) (x y : X) :
    total k (fun s r ↦ amplitude k u s r j x y) ≤
      22 * m k * (R j * max (a k u j x) (a k u j y)) := by
  apply (mono fun s r ↦ amplitude_full u s r j x y).trans
  rw [mul,add]
  apply (mul_le_mul_of_nonneg_left (add_le_add (price_mean hk u j x) (price_mean hk u j y))
    (R_pos j).le).trans
  have hm := m_pos k
  have hr := R_pos j
  linarith [mul_le_mul_of_nonneg_left (le_max_left (a k u j x) (a k u j y))
    (mul_pos hm hr).le,mul_le_mul_of_nonneg_left (le_max_right (a k u j x) (a k u j y))
    (mul_pos hm hr).le]

lemma amplitude_mean (hk : Space k X) (u : ℝ) (hj : j ∈ levels k) (x y : X) :
    total k (fun s r ↦ amplitude k u s r j x y) ≤
      44 * m k * (R j * |a k u j x - a k u j y| + budget k u j x y) := by
  have hm := m_pos k
  have ht := mul_nonneg hm.le (budget_nn k u j x y)
  by_cases ha : a k u j x = a k u j y
  · rw [ha,sub_self,abs_zero,mul_zero,zero_add]
    by_cases he : ∀ s : Offset k, (cut k u s j x ↔ cut k u s j y) ∧
        ordinal k u s j x = ordinal k u s j y
    · linarith [stable_total hj ha he]
    obtain ⟨s,hs⟩ := not_forall.mp he
    have hb := budget_changed hk hj s (not_and_or.mp hs)
    apply (full hk u j x y).trans
    linarith [mul_le_mul_of_nonneg_left hb hm.le]
  apply (full hk u j x y).trans
  linarith [mul_le_mul_of_nonneg_left (growth_gap ha) (mul_pos hm (R_pos j)).le]

lemma amplitude_sum (hk : Space k X) (u : ℝ) (x y : X) :
    (∑ j ∈ levels k, total k (fun s r ↦ amplitude k u s r j x y)) ≤
      44 * m k * ((4 * (q k : ℝ) + 11) * T k u x y) := by
  apply (sum_le_sum fun j hj ↦ amplitude_mean hk u hj x y).trans
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (m_pos _).le)
  change T k u x y + _ ≤ _
  linarith [budget_sum k u x y]

lemma log_bound (hk : 1 ≤ k) : (q k : ℝ) ≤ 6 * Scales.ell k := by
  have h := log_le_log (K_pos k) (K_upper hk)
  rw [log_mul (by norm_num) (Scales.K_pos hk).ne'] at h
  have he := Scales.ell_ge hk
  unfold Scales.ell at he ⊢
  linarith [q_bound k,log_two_lt_d9]

lemma hinge_loss (hk : 1 ≤ k) :
    (1 + (hingeCount k : ℝ)) * 44 * (4 * (q k : ℝ) + 11) ≤ 30000 * Scales.ell k ^ 2 := by
  have hq := log_bound hk
  have he := Scales.ell_ge hk
  have hp : (1 + (hingeCount k : ℝ)) * 44 ≤ 748 * Scales.ell k := by
    unfold hingeCount
    push_cast
    linarith
  have ht : 4 * (q k : ℝ) + 11 ≤ 35 * Scales.ell k := by linarith
  apply (mul_le_mul hp ht (by positivity) (by linarith)).trans
  linarith [sq_nonneg (Scales.ell k)]

lemma price_sum (hk : Space k X) (u : ℝ) (x y : X) :
    total k (fun s r ↦ priceBound k u s r x y) ≤
      770 * m k * K k * dist x y + 30008 * Scales.ell k ^ 2 * m k * T k u x y := by
  have hm := m_pos k
  have ht := T_nn k u x y
  have he := Scales.ell_ge hk.positive
  have hv : 1 ≤ Scales.ell k ^ 2 * m k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) (m_ge k)
  unfold priceBound
  rw [add,sum_swap]
  simp only [add,mul_right,mul,sum_add_distrib,← sum_mul,← mul_sum]
  have hp : (∑ j ∈ levels k, total k (fun s r ↦ p k u s r j x)) ≤ 770 * m k * K k := by
    apply (sum_le_sum fun j _ ↦ price_mean hk u j x).trans
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (a_sum hk u x) hm.le]
  have ha := mul_le_mul_of_nonneg_left (amplitude_sum hk u x y)
    (show (0:ℝ) ≤ 1 + hingeCount k by positivity)
  have hl := mul_le_mul_of_nonneg_right (hinge_loss hk.positive) (mul_nonneg hm.le ht)
  linarith [stop_total k u x y,mul_le_mul_of_nonneg_right hp
    (dist_nonneg (x := x) (y := y)),mul_le_mul_of_nonneg_right hv ht]

end Spatial

end OnlineMetricMatching.SegmentGuides
