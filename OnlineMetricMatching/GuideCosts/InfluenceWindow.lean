module

public import OnlineMetricMatching.GuideCosts.StableSegments

/-!
# The range of spatial changes

A single residue-independent bound covers changed segments and the windows
of changed incidences. There are at most twice the window length plus one
levels near the last change. The lower levels cost a geometric sum.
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

lemma Rq (k : ℕ) : R (q k) = m k ^ 3 := q_pow k

lemma sq_le (k : ℕ) : m k ^ 2 ≤ R (q k) := by
  rw [Rq]
  exact pow_le_pow_right₀ (m_ge k) (by decide)

lemma K_le (k : ℕ) : K k ≤ R (q k) := (cube k).1.trans_eq (Rq k).symm

lemma influence_T (k : ℕ) (u : ℝ) (x y : X) : influence k u x y ≤ 2 * T k u x y :=
  (le_mul_of_one_le_left (influence_nn ..) (one_le_pow₀ (m_ge k))).trans
    (influence_le k u x y)

def budget (k : ℕ) (u : ℝ) (j : ℕ) (x y : X) : ℝ :=
  if R j ≤ influence k u x y * R (q k) then
    min (2 * T k u x y) (2 * R (q k) * R j) else 0

lemma budget_nn (k : ℕ) (u : ℝ) (j : ℕ) (x y : X) :
    0 ≤ budget k u j x y := by
  have := T_nn k u x y
  have := R_pos (q k)
  have := R_pos j
  unfold budget
  split <;> positivity

lemma budget_changed (hk : Space k X) (hj : j ∈ levels k) (σ : Offset k)
    (h : (¬ (cut k u σ j x ↔ cut k u σ j y)) ∨ ordinal k u σ j x ≠ ordinal k u σ j y) :
    R j * max (a k u j x) (a k u j y) ≤ budget k u j x y := by
  obtain ⟨hl,ht⟩ := growth_at_disagreement k u σ j hj x y h
  have he : R j ≤ influence k u x y * R (q k) := hl.trans
    (le_mul_of_one_le_right (influence_nn ..) ((one_le_pow₀ (m_ge k)).trans (sq_le k)))
  rw [budget,ite_eq_left he]
  refine le_min ht ?_
  rw [mul_comm (R j)]
  exact mul_le_mul_of_nonneg_right ((max_le (a_bound hk u j x) (a_bound hk u j y)).trans
    (mul_le_mul_of_nonneg_left (K_le k) (by norm_num))) (R_pos j).le

lemma budget_window {S : Finset ℕ} (hs : S ⊆ window k j)
    (hr : ∀ c ∈ S, R c ≤ influence k u x y) :
    m k^2 * (∑ c ∈ S, R c) ≤ 2 * budget k u j x y := by
  by_cases hn : S.Nonempty
  · obtain ⟨c,hc⟩ := hn
    have he : R j ≤ influence k u x y * R (q k) := by
      apply (R_mono.monotone (mem_filter.mp (hs hc)).2.2).trans
      rw [show R (c+q k) = R c * R (q k) from pow_add ..]
      exact mul_le_mul_of_nonneg_right (hr c hc) (R_pos _).le
    rw [budget,ite_eq_left he,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · have ht := dyadic_sum S (influence_nn ..) hr
      change (∑ c ∈ S, R c) ≤ _ at ht
      linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (m k)),influence_le k u x y]
    · have ht : (∑ c ∈ S, R c) ≤ 2 * R j := dyadic_sum S (R_pos _).le
        fun _ hc ↦ R_mono.monotone (mem_filter.mp (hs hc)).2.1
      apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
      linarith [mul_le_mul_of_nonneg_right (sq_le k) (R_pos j).le,
        mul_pos (R_pos (q k)) (R_pos j)]
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero]
  exact mul_nonneg (by norm_num) (budget_nn ..)

private lemma middle_card (S : Finset ℕ) (v : ℝ) (q : ℕ)
    (hs : ∀ i ∈ S, v < R i * R q ∧ R i ≤ v * R q) :
    S.card ≤ 2 * q + 1 := by
  by_cases hn : S.Nonempty
  · let b := S.min' hn
    have hb := (hs b (min'_mem S hn)).1
    have hsub : S ⊆ Icc b (b+2*q) := by
      intro i hi
      refine mem_Icc.mpr ⟨min'_le S i hi,R_mono.le_iff_le.mp ?_⟩
      apply (hs i hi).2.trans
      rw [show R (b+2*q) = R b * R q * R q by
        rw [two_mul,← add_assoc]; simp only [R,pow_add]]
      exact mul_le_mul_of_nonneg_right hb.le (R_pos _).le
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma budget_sum (k : ℕ) (u : ℝ) (x y : X) :
    (∑ j ∈ levels k, budget k u j x y) ≤ (4 * (q k : ℝ) + 10) * T k u x y := by
  let v := influence k u x y
  let S := (levels k).filter fun j ↦ R j ≤ v * R (q k)
  let low := fun j ↦ R j * R (q k) ≤ v
  have hq := R_pos (q k)
  have hv : 0 ≤ v := influence_nn ..
  have ht := T_nn k u x y
  have hl : (∑ j ∈ S.filter low, R j) ≤ 2 * (v / R (q k)) :=
    dyadic_sum _ (div_nonneg hv hq.le) fun j hj ↦ (le_div_iff₀ hq).mpr (mem_filter.mp hj).2
  have hc := middle_card (S.filter fun j ↦ ¬low j) v (q k) fun j hj ↦
    ⟨lt_of_not_ge (mem_filter.mp hj).2,(mem_filter.mp (mem_filter.mp hj).1).2⟩
  unfold budget
  rw [← sum_filter]
  change (∑ j ∈ S, min (2 * T k u x y) (2 * R (q k) * R j)) ≤ _
  rw [← sum_filter_add_sum_filter_not S low]
  apply (add_le_add (sum_le_sum fun j _ ↦ min_le_right _ _)
    (sum_le_sum fun j _ ↦ min_le_left _ _)).trans
  rw [← mul_sum,sum_const,nsmul_eq_mul]
  have hc' : ((S.filter fun j ↦ ¬low j).card : ℝ) ≤ 2 * (q k : ℝ) + 1 := by exact_mod_cast hc
  have hh : 2 * R (q k) * (∑ j ∈ S.filter low, R j) ≤ 4 * v := by
    apply (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 * R (q k))).trans
    exact le_of_eq (by field_simp; ring)
  have hv' : v ≤ 2 * T k u x y := influence_T ..
  linarith [mul_le_mul_of_nonneg_right hc' ht]

end Spatial

end OnlineMetricMatching.SegmentGuides
