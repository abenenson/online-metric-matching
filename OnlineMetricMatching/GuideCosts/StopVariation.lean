module

public import OnlineMetricMatching.GuideCosts.IncidentVariation

/-!
# Variation of the stop charges

Stops above the last changed protecting interval are identical. Below it
the lower endpoint at each position belongs to just one segment. Charging
that segment's indicator sums the remaining radii without a guide factor.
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

def stops (k : ℕ) (u : ℝ) (x y : X) :=
  (positions k).filter fun c ↦ R c ≤ influence k u x y

lemma stop_one (u : ℝ) (σ : Offset k) (r : ℕ) (x y : X) :
    Z k u σ r x - Z k u σ r y ≤
      ∑ c ∈ stops k u x y, m k^2 * R c * ind (ordinal k u σ c x = r) := by
  have nn (c : ℕ) : 0 ≤ m k^2 * R c * ind (ordinal k u σ c x = r) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (R_pos _).le) (Scales.ind_nn _)
  have hz : 0 ≤ Z k u σ r y := by
    unfold Z
    split
    · exact mul_nonneg (sq_nonneg _) (R_pos _).le
    exact le_rfl
  by_cases hd : 0 < D k u σ r x
  · have hp : present k u σ r x := by
      by_contra h
      simp [D,h] at hd
    obtain ⟨hc,ho⟩ := (D_characterization hd).mp ⟨hp,rfl⟩
    rcases le_or_gt (R (D k u σ r x)) (influence k u x y) with hl | hl
    · have hm : D k u σ r x ∈ stops k u x y := mem_filter.mpr ⟨(mem_filter.mp hc.1).1,hl⟩
      apply (sub_le_self _ hz).trans
      apply le_trans _ (single_le_sum (fun c _ ↦ nn c) hm)
      simp [Z,hd,ind,ho]
    have he : ∀ c, D k u σ r x ≤ c → (c ∈ free k u x ↔ c ∈ free k u y) :=
      fun _ h ↦ free_above (hl.trans_le (R_mono.monotone h))
    have hy := (D_characterization (x := y) hd).mpr
      ⟨(cut_agree σ he).mp hc,(ordinal_agree σ he (Nat.sub_le _ _)).symm.trans ho⟩
    rw [Z,Z,hy.2,sub_self]
    exact sum_nonneg fun c _ ↦ nn c
  rw [Z,ite_eq_right hd]
  exact (sub_nonpos.mpr hz).trans (sum_nonneg fun c _ ↦ nn c)

lemma stop_path (u : ℝ) (σ : Offset k) (x y : X) :
    (∑ r ∈ guides k, |Z k u σ r x - Z k u σ r y|) ≤ 8 * T k u x y := by
  let charge := fun r c (z : X) ↦ m k^2 * R c * ind (ordinal k u σ c z = r)
  have nn (r c : ℕ) (z : X) : 0 ≤ charge r c z :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (R_pos _).le) (Scales.ind_nn _)
  apply le_trans (b := ∑ r ∈ guides k, ∑ c ∈ stops k u x y, (charge r c x + charge r c y))
  · refine sum_le_sum fun r _ ↦ ?_
    rw [sum_add_distrib,abs_sub_le_iff]
    refine ⟨(stop_one u σ r x y).trans (le_add_of_nonneg_right
      (sum_nonneg fun c _ ↦ nn r c y)),?_⟩
    have h := stop_one u σ r y x
    rw [show stops k u y x = stops k u x y by rw [stops,stops,influence_symm k u y x]] at h
    exact h.trans (le_add_of_nonneg_left (sum_nonneg fun c _ ↦ nn r c x))
  rw [sum_comm]
  simp only [charge,sum_add_distrib,← mul_sum,activeWeight_sum,mul_one]
  have ht : (∑ c ∈ stops k u x y, R c) ≤ 2 * influence k u x y :=
    dyadic_sum _ (influence_nn ..) fun _ hc ↦ (mem_filter.mp hc).2
  linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (m k)),influence_le k u x y]

lemma stop_total (k : ℕ) (u : ℝ) (x y : X) :
    total k (fun s r ↦ |Z k u s r x - Z k u s r y|) ≤ 8 * T k u x y :=
  mean_le fun s ↦ stop_path u s x y

end Spatial

end OnlineMetricMatching.SegmentGuides
