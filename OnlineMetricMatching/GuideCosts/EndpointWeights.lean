module

public import OnlineMetricMatching.GrowthAndCuts.SegmentNumbers
public import OnlineMetricMatching.GuideCosts.SegmentCharges
public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace

/-!
# Endpoint weights averaged over offsets

Each cut has two incident labels. Summing over those labels before averaging
over the common residue controls the window contribution by a geometric
sum. This bounds the mean weight without conditioning on segment changes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}

lemma mean_add (u v : Offset k → ℝ) :
    offsetMean k (fun t ↦ u t + v t) = offsetMean k u + offsetMean k v := by
  rw [offsetMean,offsetMean,offsetMean,sum_add_distrib,add_div]

lemma mean_mul (a : ℝ) (u : Offset k → ℝ) :
    offsetMean k (fun t ↦ a * u t) = a * offsetMean k u := by
  rw [offsetMean,offsetMean,← mul_sum,mul_div_assoc]

lemma mean_const (k : ℕ) (v : ℝ) : offsetMean k (fun _ ↦ v) = v := by
  rw [offsetMean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ v (m_pos k).ne'

lemma mean_sum {α : Type} (S : Finset α) (f : Offset k → α → ℝ) :
    offsetMean k (fun t ↦ ∑ r ∈ S, f t r) = ∑ r ∈ S, offsetMean k (fun t ↦ f t r) := by
  unfold offsetMean
  rw [sum_comm,sum_div]

lemma mean_mono {u v : Offset k → ℝ} (h : ∀ t, u t ≤ v t) : offsetMean k u ≤ offsetMean k v :=
  div_le_div_of_nonneg_right (sum_le_sum fun t _ ↦ h t) (m_pos k).le

lemma mean_le {u : Offset k → ℝ} {v : ℝ} (h : ∀ t, u t ≤ v) : offsetMean k u ≤ v :=
  (mean_mono (v := fun _ ↦ v) h).trans (mean_const k v).le

lemma activeWeight_nn (z : ℝ) (s : Offset k) (r j : ℕ) (x : X) :
    0 ≤ ind (ordinal k z s j x = r) := Scales.ind_nn _

lemma activeWeight_sum (z : ℝ) (s : Offset k) (j : ℕ) (x : X) :
    (∑ r ∈ guides k, ind (ordinal k z s j x = r)) = 1 := by
  rw [sum_eq_single_of_mem _ (ordinal_mem s z j x)]
  · simp [ind]
  intro r _ hr
  simp [ind,Ne.symm hr]

lemma I_nn (z : ℝ) (s : Offset k) (r c : ℕ) (x : X) :
    0 ≤ I k z s r c x := Scales.ind_nn _

lemma I_sum (z : ℝ) (s : Offset k) (c : ℕ) (x : X) :
    (∑ r ∈ guides k, I k z s r c x) ≤ 2 * ind (cut k z s c x) := by
  by_cases h : cut k z s c x
  · rw [ind,ite_eq_left h,mul_one]
    apply le_trans (b := ∑ r ∈ guides k,
      (ind (ordinal k z s c x = r) + ind (ordinal k z s (c-1) x = r)))
    · refine sum_le_sum fun r _ ↦ ?_
      simp only [I,endpoint,h,true_and,ind]
      split_ifs <;> norm_num; tauto
    rw [sum_add_distrib,activeWeight_sum,activeWeight_sum]
    norm_num
  simp [I,endpoint,h,ind]

lemma I_mean (z : ℝ) (c : ℕ) (x : X) :
    offsetMean k (fun s ↦ ∑ r ∈ guides k, I k z s r c x) ≤ 2 / m k := by
  apply (mean_mono (fun s ↦ I_sum z s c x)).trans
  rw [mean_mul,cut_mean,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (m_pos k).le
  unfold ind
  split <;> norm_num

lemma dyadic_sum (S : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hs : ∀ i ∈ S, (2:ℝ)^i ≤ u) :
    (∑ i ∈ S, (2:ℝ)^i) ≤ 2 * u := by
  by_cases h : S.Nonempty
  · have hsub : S ⊆ range (S.max' h + 1) :=
      fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
    have ht := geom_sum_mul (2:ℝ) (S.max' h + 1)
    rw [pow_succ] at ht
    linarith [hs _ (max'_mem S h)]
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
  positivity

lemma window_sum (k j : ℕ) : (∑ c ∈ window k j, (2:ℝ)^c / 2^j) ≤ 2 := by
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact dyadic_sum _ (by positivity) fun _ hc ↦
    pow_le_pow_right₀ (by norm_num) (mem_filter.mp hc).2.1

lemma w_ge (z : ℝ) (s : Offset k) (r j : ℕ) (x : X) :
    (m k)⁻¹ + m k * ind (ordinal k z s j x = r) ≤ w k z s r j x :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun c _ ↦
    mul_nonneg (div_nonneg (R_pos c).le (R_pos j).le) (I_nn ..)))

lemma w_lower (z : ℝ) (s : Offset k) (r j : ℕ) (x : X) :
    (m k)⁻¹ ≤ w k z s r j x :=
  (le_add_of_nonneg_right (mul_nonneg (m_pos k).le (activeWeight_nn ..))).trans (w_ge ..)

lemma w_pos (z : ℝ) (s : Offset k) (r j : ℕ) (x : X) :
    0 < w k z s r j x := (inv_pos.mpr (m_pos k)).trans_le (w_lower ..)

lemma w_mean (hk : 1 ≤ k) (z : ℝ) (j : ℕ) (x : X) :
    offsetMean k (fun s ↦ ∑ r ∈ guides k, w k z s r j x) ≤ 11 * m k := by
  have hm := m_pos k
  have hb : ((guides k).card : ℝ) * (m k)⁻¹ ≤ 6 * m k := by
    rw [← div_eq_mul_inv,div_le_iff₀ hm]
    linarith [guide_count hk]
  have ht (s : Offset k) : (∑ r ∈ guides k, w k z s r j x) =
      ((guides k).card : ℝ) * (m k)⁻¹ + m k +
      ∑ c ∈ window k j, (2^c / 2^j * m k^2) * ∑ r ∈ guides k, I k z s r c x := by
    unfold w
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,activeWeight_sum,
      mul_one,← mul_sum,sum_comm]
    simp only [R,mul_sum]
    congr 1
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun r _ ↦ ?_
    ring
  simp_rw [ht]
  rw [mean_add,mean_const,mean_sum]
  have hu : (∑ c ∈ window k j, offsetMean k (fun s ↦ 2^c / 2^j * m k^2 *
      ∑ r ∈ guides k, I k z s r c x)) ≤ 4 * m k := by
    calc
      _ ≤ ∑ c ∈ window k j, (2:ℝ)^c / 2^j * (2 * m k) := by
        refine sum_le_sum fun c _ ↦ ?_
        rw [mean_mul]
        apply (mul_le_mul_of_nonneg_left (I_mean z c x) (by positivity)).trans
        exact le_of_eq (by field_simp)
      _ ≤ _ := by
        rw [← sum_mul]
        nlinarith [window_sum k j]
  linarith


theorem mean_sum_weight_le (hk : Space k X) (u : ℝ) : MeanWeightBound (X := X) k u 11 :=
  fun j _ x ↦ w_mean hk.positive u j x

lemma w_segment {x : X} (hr : ordinal k u σ j x = r) : m k ≤ w k u σ r j x := by
  apply le_trans _ (w_ge ..)
  simp only [ind,hr,ite_true,mul_one]
  exact le_add_of_nonneg_left (inv_nonneg.mpr (m_pos k).le)

lemma w_endpoint {x : X} (he : endpoint k u σ r c x) (hl : c ≤ j) (hu : j ≤ c+q k) :
    R c / R j * m k^2 ≤ w k u σ r j x := by
  have hp : c ∈ positions k := (mem_filter.mp he.1.1).1
  have hw : c ∈ window k j := mem_filter.mpr ⟨hp,hl,hu⟩
  unfold w
  apply le_trans _ (le_add_of_nonneg_left (add_nonneg (inv_nonneg.mpr (m_pos k).le)
    (mul_nonneg (m_pos k).le (activeWeight_nn ..))))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (single_le_sum (fun a _ ↦
    mul_nonneg (div_nonneg (R_pos a).le (R_pos j).le) (I_nn u σ r a x)) hw)
  simp [I,ind,he]

end OnlineMetricMatching.SegmentGuides
