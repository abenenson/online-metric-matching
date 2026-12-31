module

public import OnlineMetricMatching.GuideCosts.HingeWeights
public import OnlineMetricMatching.SplitCompetition.WinningCenter

/-!
# Uniform variation of the guide prices

Within one group the minimum changes by at most the normalized distance.
A change of group instead pays both price weights. The resulting bound
also controls the correction term and is independent of all price coins.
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


def amplitude (k : ℕ) (u : ℝ) (σ : Offset k) (r j : ℕ) (x y : X) :=
  R j * (if group k u σ j x = group k u σ j y then |p k u σ r j x - p k u σ r j y|
    else p k u σ r j x + p k u σ r j y)

lemma amplitude_full (u : ℝ) (σ : Offset k) (r j : ℕ) (x y : X) :
    amplitude k u σ r j x y ≤ R j * (p k u σ r j x + p k u σ r j y) := by
  unfold amplitude
  apply mul_le_mul_of_nonneg_left _ (R_pos j).le
  split
  · simpa [abs_of_pos (p_pos ..)] using abs_sub (p k u σ r j x) (p k u σ r j y)
  exact le_rfl

lemma amplitude_diff (u : ℝ) (σ : Offset k) (r j : ℕ) (x y : X) :
    R j * |p k u σ r j x - p k u σ r j y| ≤ amplitude k u σ r j x y := by
  unfold amplitude
  apply mul_le_mul_of_nonneg_left _ (R_pos j).le
  split
  · exact le_rfl
  simpa [abs_of_pos (p_pos ..)] using abs_sub (p k u σ r j x) (p k u σ r j y)

lemma competition_variation (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k)
    (r : ℕ) (x y : X) :
    R j * |p k u σ r j x * F k u σ N z j x - p k u σ r j y * F k u σ N z j y| ≤
      p k u σ r j x * dist x y + amplitude k u σ r j x y := by
  have hp := R_pos j
  have hx := p_pos u σ r j x
  have hy := p_pos u σ r j y
  unfold amplitude
  split
  · next hg =>
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le _ (p k u σ r j x *
      F k u σ N z j y) _) hp.le)
    rw [mul_add,← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos hx]
    apply add_le_add
    · apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (F_lip hn z hj hg) hx.le) hp.le)
      exact le_of_eq (by field_simp)
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (F_abs hn z hj y)) hp.le
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hx.le dist_nonneg))
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_trans (abs_sub ..)
  rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_pos hy]
  exact add_le_add (mul_le_of_le_one_right hx.le (F_abs hn z hj x))
    (mul_le_of_le_one_right hy.le (F_abs hn z hj y))

lemma clamp_factor (a b t : ℝ) : |a * clamp t - b * clamp t| ≤ |a - b| := by
  rw [← sub_mul,abs_mul,abs_of_nonneg (clamp_bounds t).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (clamp_bounds t).2

def priceBound (k : ℕ) (u : ℝ) (σ : Offset k) (r : ℕ) (x y : X) :=
  (∑ j ∈ Scales.levels k, (p k u σ r j x * dist x y +
    (1 + hingeCount k : ℝ) * amplitude k u σ r j x y)) + |Z k u σ r x - Z k u σ r y|

lemma price_variation (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) (x y : X) (o : Coins) :
    |price k u σ N r o x - price k u σ N r o y| ≤ priceBound k u σ r x y := by
  unfold price priceBound
  rw [add_sub_add_comm,← sum_sub_distrib]
  apply le_trans (abs_add_le ..)
  refine add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj ↦ ?_))
    (clamp_factor ..)
  have hj' : j ≤ L k := by simpa [Scales.levels] using hj
  have hp := R_pos j
  rw [← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos hp]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) hp.le)
  rw [mul_add,add_mul 1,one_mul,← add_assoc]
  apply add_le_add (competition_variation hn o.color hj' r x y)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((clamp_factor ..).trans (phi_lip hk u σ r j x y)) hp.le)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (amplitude_diff ..) (by positivity)

end OnlineMetricMatching.SegmentGuides
