module

public import OnlineMetricMatching.GuideDerivatives.ColorFamilies

/-!
# Total mass of the upper faces

The number of color families is the number of levels times twice the
number of dyadic classes. The private coordinates are singletons. Their
joint face contribution is at most one even when counted across guides.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}


namespace Competition
open Integration (rate_end)
variable {δ : Type} [Fintype δ]

lemma group_count (hk : 1 ≤ k) : (Fintype.card (Groups k) : ℝ) ≤ 40 * K k ^ 2 := by
  have h := K_ge k
  have hp := K_pos k
  have hc : ((classes k).card : ℝ) ≤ 4 * K k := by
    linarith [classes_bound k,Real.log_le_sub_one_of_pos hp]
  have hl : ((Scales.levels k).card : ℝ) ≤ 5 * K k := by
    simp only [Scales.levels,card_range,Nat.cast_add,Nat.cast_one]
    linarith [L_bound hk]
  simp only [Groups,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  linarith [mul_le_mul hl hc (by positivity) (by positivity)]

omit [MetricSpace X] [Fintype X] in
theorem face_bound (hk : 1 ≤ k) (N : Nets X) (hd : (Fintype.card δ : ℝ) ≤ 100 * K k ^ 2) :
    ∑ c : Coord k N δ, Integration.endpoint rates c ≤ 1 := by
  have hp := K_pos k
  have hn : 0 ≤ (K k ^ 90)⁻¹ := by positivity
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  have hc (l : Groups k) :
      ∑ t : Fin (count N l), Integration.endpoint rates (Sum.inl ⟨l,t⟩ : Coord k N δ)
        ≤ (K k ^ 90)⁻¹ := by
    simp only [Integration.endpoint,rates,sizes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact rate_end _
  have he (d : δ) : Integration.endpoint rates (Sum.inr d : Coord k N δ) ≤ (K k ^ 90)⁻¹ := by
    simpa only [Integration.endpoint,rates,sizes,Nat.cast_one,one_mul] using rate_end (k := k) 1
  apply (add_le_add (sum_le_sum fun l _ ↦ hc l) (sum_le_sum fun d _ ↦ he d)).trans
  rw [sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,← add_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_add (group_count hk) hd) hn).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  have h := pow_le_pow_left₀ (by norm_num) (K_ge k) 3
  have hu : 140 ≤ K k ^ 88 := by
    linarith [pow_le_pow_right₀ (by linarith [K_ge k] : 1 ≤ K k) (by decide : 3 ≤ 88)]
  rw [show K k ^ 90 = K k ^ 88 * K k ^ 2 by rw [← pow_add]]
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (K k))]

end Competition

end OnlineMetricMatching.SegmentGuides
