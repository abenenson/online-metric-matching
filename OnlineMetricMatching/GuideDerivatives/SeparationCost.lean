module

public import OnlineMetricMatching.GuideDerivatives.SelectedSlope
public import OnlineMetricMatching.GuideDerivatives.HingeMaximum
public import OnlineMetricMatching.SplitCompetition.FirstSeparation
public import OnlineMetricMatching.DistanceReduction.ReplayCost

/-!
# The combined derivative pays first separation

Multiply the winning derivative by the number of active hinges before
adding the correction derivative. For a common winning coin the supporting
line gives nonnegativity. A different coin gives at least half the arriving
weight times the radius, which covers first separation.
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

namespace Competition
variable {t : ↥(guides k)}

variable {S : Type} [Fintype S] {n : ℕ}

variable (hk : Space k X) (hn : Valid k u σ N) (v : S → X) (t : ↥(guides k))
  (xs : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)

include hk hn


lemma combined (x : X) (j : ℕ) :
    ∃ d : ℕ, d ≤ hingeCount k ∧ ∀ y (ω : Sample k N),
      R j * p k u σ t j x * ind (first k u σ N (colors ω) j x y) ≤
        2 * (d * gain u σ t j x y ω + (correction u σ t j y - correction u σ t j x)) := by
  obtain ⟨d,_,hd,hl,hm⟩ := price_maximum hk u σ t j x
  refine ⟨d,hd,fun y ω ↦ ?_⟩
  have hr := (R_pos j).le
  by_cases he : sameCoin k u σ N (colors ω) j x y
  · have hf : ¬first k u σ N (colors ω) j x y :=
      fun h ↦ first_coin_ne hk hn h (Prod.ext he.1.symm he.2.symm)
    simp only [gain,correction,ind,he,hf,ite_true,ite_false,mul_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left (hm y) hr]
  apply le_trans (mul_le_of_le_one_right (mul_nonneg hr (p_pos ..).le) (Scales.ind_le _))
  simp only [gain,correction,ind,he,ite_false,mul_zero,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left hl hr,
    mul_nonneg hr (phi_nn k (p k u σ t j y))]

variable {P : Lottery (Sample k N)}

lemma separation_cost (hP : Sampled hk hn v P) (hj : j ∈ Scales.levels k) :
    R j * p k u σ t j (xs i) * P.mean (fun ω ↦ ind
        (first k u σ N (colors ω) j (xs i) (recommendation hk hn v t xs h i ω))) ≤
      2 * (hingeCount k * rate k (N j (group k u σ j (xs i))).count + rate k 1) *
        step hk hn v t xs h i := by
  obtain ⟨d,hd,he⟩ := combined hk hn t (xs i) j
  rw [← P.mul]
  apply le_trans (P.mono fun ω ↦ he (recommendation hk hn v t xs h i ω) ω)
  rw [P.mul,P.add,P.mul,mul_assoc 2,add_mul,mul_assoc (hingeCount k : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ (correction_bound hk hn v t xs h i hP hj)
  apply (mul_le_mul_of_nonneg_left (gain_bound hk hn v t xs h i hP hj)
    (Nat.cast_nonneg d)).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (mul_nonneg (zero_le_one.trans (Integration.rate_ge _)) ((step_bounds hk hn v t xs h).2 i))

end Competition

end OnlineMetricMatching.SegmentGuides
