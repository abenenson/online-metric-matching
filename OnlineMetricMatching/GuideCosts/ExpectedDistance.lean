module

public import OnlineMetricMatching.GuideCosts.SpatialSum

/-!
# Expected sum of the guide distances

For each threshold, sum the fixed metrics over all guides and average over
the common residue. The remaining dependence on the threshold is linear in
the growth variation. Its expectation bound applies directly to the outer lottery.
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

lemma distance_sum (hk : Space k X) {B : Family k X} (u : ℝ)
    (hB : ∀ s, Valid k u s (B u s)) (x y : X) :
    total k (fun s r ↦ guideDist k u s (B u s) r x y) ≤
      818 * m k * K k * dist x y + 30008 * Scales.ell k ^ 2 * m k * T k u x y := by
  have hm := m_ge k
  have hp := m_pos k
  have h₁ : m k ≤ m k ^ 3 := by
    simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by decide)
  have h₂ : ((guides k).card : ℝ) ≤ 48 * m k * K k := by
    linarith [guide_count hk.positive,
      mul_le_mul_of_nonneg_left (h₁.trans (cube k).2.le) hp.le]
  apply (mono fun s r ↦ Auxiliary.distance_le hk (hB s) r x y).trans
  rw [add]
  have h₃ : total k (fun _ _ ↦ dist x y) = (guides k).card * dist x y := by
    simp only [total,sum_const,nsmul_eq_mul,mean_const]
  rw [h₃]
  linarith [price_sum hk u x y,mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := x) (y := y))]

lemma exchange (P : Lottery ℝ) (f : ℝ → Offset k → ℕ → ℝ) :
    (∑ r ∈ guides k, P.mean (fun u ↦ offsetMean k (fun s ↦ f u s r))) =
      P.mean (fun u ↦ total k (f u)) := by
  simp only [Lottery.mean,total,mean_sum,mul_sum]
  rw [sum_comm]

lemma average_affine (P : Lottery ℝ) (f : ℝ → ℝ) (v w : ℝ) :
    P.mean (fun u ↦ v + w * f u) = v + w * P.mean f := by
  simp only [Lottery.mean,mul_add,sum_add_distrib,← sum_mul,P.total,one_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ mul_left_comm ..

end Spatial

def distanceLoss (k : ℕ) : ℝ := 10^12 * Scales.ell k ^ 2

/-- Sum the expected guide distances for any fixed pair and valid family of nets. -/
theorem sum_guideDist_le (hk : Space k X) {P : Lottery ℝ} {B : Family k X}
    (hP : GrowthVariationBound (X := X) k P 71680) (hB : ∀ u σ, Valid k u σ (B u σ)) :
    GuideDistanceBound k P B (distanceLoss k) := by
  intro x y
  rw [Spatial.exchange P (fun u s r ↦ guideDist k u s (B u s) r x y)]
  let v := 818 * m k * K k * dist x y
  let w := 30008 * Scales.ell k ^ 2 * m k
  apply le_trans (b := P.mean (fun u ↦ v + w * T k u x y))
  · exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Spatial.distance_sum hk (B := B) _ (hB _) x y) (P.nonneg i)
  rw [Spatial.average_affine P (fun u ↦ T k u x y) v w]
  have hm := m_pos k
  have hK := K_pos k
  have hd : 0 ≤ dist x y := dist_nonneg
  have hw : 0 ≤ w := by unfold w; positivity
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hP x y) hw)).trans
  have hn := mul_nonneg (mul_nonneg hm.le hK.le) hd
  have he := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (Scales.ell_ge hk.positive)) hn
  unfold v w distanceLoss
  linarith

end OnlineMetricMatching.SegmentGuides
