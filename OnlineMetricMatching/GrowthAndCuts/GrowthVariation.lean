module

public import OnlineMetricMatching.GrowthAndCuts.UniformThreshold
public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace

/-!
# Expected variation of the growth classes

The larger of two unequal selected powers witnesses a change in a threshold.
The dyadic sum over possible witnesses is bounded by the two local growth
windows. Summation uses only the individual threshold probabilities.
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


private def candidates (k j : ℕ) (x y : X) :=
  (classes k).filter fun b ↦ 2^b ≤ G 7 j x + G 7 j y

private lemma candidate_sum (k j : ℕ) (x y : X) :
    (∑ b ∈ candidates k j x y, (2:ℝ)^b) ≤ 2 * (G 7 j x + G 7 j y) :=
  Scales.dyadic_sum _ (by linarith [G_lower 7 j x,G_lower 7 j y])
    fun _ h ↦ (mem_filter.mp h).2

private lemma change_one (h : a k u j y ≤ a k u j x) :
    a k u j x - a k u j y ≤
      ∑ b ∈ candidates k j x y, (2:ℝ)^b * ind (toggled j b x y u) := by
  have hp (b : ℕ) : 0 ≤ (2:ℝ)^b * ind (toggled j b x y u) :=
    mul_nonneg (by positivity) (Scales.ind_nn _)
  rcases h.eq_or_lt with he | hl
  · rw [he,sub_self]
    exact sum_nonneg fun b _ ↦ hp b
  let b := index k u j x
  have hm : b ∈ candidates k j x y :=
    mem_filter.mpr ⟨index_class ..,(a_upper ..).trans
      (le_add_of_nonneg_right (by linarith [G_lower 7 j y]))⟩
  have ht : toggled j b x y u := by
    intro he
    have hb : b ∈ passing k u j y := mem_filter.mpr
      ⟨index_class ..,he.mp (mem_filter.mp (index_mem k u j x)).2⟩
    have hh : b ≤ index k u j y := le_sup (f := id) hb
    exact hl.not_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh)
  apply le_trans _ (single_le_sum (f := fun t ↦ (2:ℝ)^t * ind (toggled j t x y u))
    (fun t _ ↦ hp t) hm)
  rw [ind,ite_eq_left ht,mul_one]
  exact sub_le_self _ (a_pos ..).le

private lemma change_le (k : ℕ) (u : ℝ) (j : ℕ) (x y : X) :
    |a k u j x - a k u j y| ≤
      ∑ b ∈ candidates k j x y, (2:ℝ)^b * ind (toggled j b x y u) := by
  rcases le_total (a k u j y) (a k u j x) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact change_one h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  have he (b : ℕ) : toggled j b y x u ↔ toggled j b x y u := not_congr iff_comm
  simpa only [candidates,add_comm (G 7 j y),he] using change_one h

private lemma average_sum (P : Lottery ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    P.mean (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, P.mean (f i) := by
  simp only [Lottery.mean,mul_sum]
  rw [sum_comm]

private lemma average_change {P : Lottery ℝ} (hp : SharedLaw k X P) (hj : j ∈ levels k)
    (x y : X) : P.mean (fun u ↦ R j * |a k u j x - a k u j y|) ≤
    2 * (G 7 j x + G 7 j y) * (256 * dist x y) := by
  let cost := fun b u ↦ 2^b * (R j * ind (toggled j b x y u))
  calc
    _ ≤ P.mean (fun u ↦ ∑ b ∈ candidates k j x y, cost b u) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (P.nonneg i)
      apply (mul_le_mul_of_nonneg_left (change_le k (P.draw i) j x y) (R_pos j).le).trans
      rw [mul_sum]
      exact sum_le_sum fun b _ ↦ (mul_left_comm ..).le
    _ = ∑ b ∈ candidates k j x y, P.mean (cost b) := average_sum P _ cost
    _ ≤ (∑ b ∈ candidates k j x y, (2:ℝ)^b) * (256 * dist x y) := by
      rw [sum_mul]
      refine sum_le_sum fun b hb ↦ ?_
      have he : P.mean (cost b) = 2^b * (R j * P.mean (fun u ↦ ind (toggled j b x y u))) := by
        simp only [Lottery.mean,cost,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (toggle_bound hp hj (mem_filter.mp hb).1 x y)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (candidate_sum k j x y) (by positivity)

theorem variation (hk : Space k X) {P : Lottery ℝ} (hp : SharedLaw k X P) :
    GrowthVariationBound (X := X) k P 71680 := by
  intro x y
  unfold T
  rw [average_sum P (levels k) (fun j u ↦ R j * |a k u j x - a k u j y|)]
  apply (sum_le_sum fun j hj ↦ average_change hp hj x y).trans
  rw [← sum_mul,← mul_sum,sum_add_distrib]
  have ht := add_le_add (G_sum hk 7 le_rfl x) (G_sum hk 7 le_rfl y)
  linarith [mul_le_mul_of_nonneg_right ht (dist_nonneg (x := x) (y := y))]

theorem exists_growth_lottery (hk : Space k X) : ∃ P : Lottery ℝ, GrowthVariationBound (X := X) k P 71680 := by
  obtain ⟨P,hP⟩ := shared_law k X
  exact ⟨P,variation hk hP⟩

end OnlineMetricMatching.SegmentGuides
