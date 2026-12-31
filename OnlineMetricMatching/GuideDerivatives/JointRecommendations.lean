module

public import OnlineMetricMatching.GuideDerivatives.FamilyRates

/-!
# One recommendation lottery for all histories

The lottery of representative samples gives an actual color tuple and
a rule for every guide. Separation and the signed stop use the same step budget
and the same draw, uniformly over all prefix lengths and histories.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}


variable {S : Type} [Fintype S] {n : ℕ}

namespace Competition

lemma split_bound (hk : Space k X) (hn : Valid k u σ N) (v : S → X) (t : ↥(guides k))
    (xs : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    {P : Lottery (Sample k N)} (hP : Sampled hk hn v P) (hj : j ∈ Scales.levels k) :
    R j * P.mean (fun ω ↦ ind
        (first k u σ N (colors ω) j (xs i) (recommendation hk hn v t xs h i ω))) ≤
      derivativeLoss k * step hk hn v t xs h i / w k u σ t j (xs i) := by
  have he := (separation_cost hk hn v t xs h i hP hj).trans
    (mul_le_mul_of_nonneg_right (combined_loss hk.positive hn hj (xs i))
      ((step_bounds hk hn v t xs h).2 i))
  rw [le_div_iff₀ (w_pos ..)]
  apply le_of_mul_le_mul_left _ (a_pos k u j (xs i))
  unfold p at he
  linarith only [he]

end Competition

open Competition

theorem separation_and_stop (hk : Space k X) (hn : Valid k u σ N) (v : S → X) :
    ∃ P : Lottery (World X S), GuideBudgetBound k u σ N v P (derivativeLoss k) := by
  obtain ⟨P,hP⟩ := Competition.project hk hn v
  refine ⟨P.map (world hk hn v),?_⟩
  intro r hr n xs h
  let t : ↥(guides k) := ⟨r,hr⟩
  obtain ⟨ht,hb⟩ := step_bounds hk hn v t xs h
  refine ⟨step hk hn v t xs h,ht,fun i ↦ ⟨hb i,?_,?_⟩⟩
  · intro j hj
    change R j * P.mean (fun ω ↦ ind (first k u σ N (colors ω) j (xs i)
      (target t v xs h i (world hk hn v ω)))) ≤ _
    simp_rw [target_world]
    exact split_bound hk hn v t xs h i hP hj
  change P.mean (fun ω ↦ Z k u σ t (target t v xs h i (world hk hn v ω)) -
    Z k u σ t (xs i)) ≤ _
  simp_rw [target_world]
  exact (signed_stop hk hn v t xs h i hP).trans
    (mul_le_mul_of_nonneg_right (singleton_loss hk.positive) (hb i))

end OnlineMetricMatching.SegmentGuides
