module

public import OnlineMetricMatching.GuideCosts.HingeWeights

/-!
# The supporting line of the hinge sum

Clearing the positive denominator in the correction derivative leaves
the number of active hinges times the weight minus the hinge sum. The
largest active threshold alone gives half the arriving weight, including
the case of equality at a threshold.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}


lemma hinge_maximum {v : ℝ} (hl : (m k)⁻¹ ≤ v) (hu : v < R (hingeCount k) / m k) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ hingeCount k ∧ v ≤ 2 * (h * v - Phi k v) ∧
      ∀ z ≤ R (hingeCount k) / m k, h * z - Phi k z ≤ h * v - Phi k v := by
  have hx : ∃ n, v < R n / m k := ⟨_,hu⟩
  let h := Nat.find hx
  have hv : v < R h / m k := Nat.find_spec hx
  have hh : h ≤ hingeCount k := Nat.find_min' hx hu
  have hp : 1 ≤ h := by
    by_contra! he
    rw [show h = 0 by omega,R,pow_zero,one_div] at hv
    exact hv.not_ge hl
  have ha (t : ℕ) (ht : t ∈ range h) : R t / m k ≤ v :=
    le_of_not_gt (Nat.find_min hx (mem_range.mp ht))
  have hd : (h : ℝ) * v - Phi k v = ∑ t ∈ range h, R t / m k := by
    rw [phi_truncate hv.le]
    have he : ∑ t ∈ range h, max 0 (v - R t / m k) =
        ∑ t ∈ range h, (v - R t / m k) :=
      sum_congr rfl fun t ht ↦ max_eq_right (sub_nonneg.mpr (ha t ht))
    rw [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  refine ⟨h,hp,hh,?_,?_⟩
  · rw [hd]
    have hm := m_pos k
    have hs : R (h-1) / m k ≤ ∑ t ∈ range h, R t / m k :=
      single_le_sum (fun t _ ↦ div_nonneg (R_pos t).le hm.le) (mem_range.mpr (by omega))
    have he : R h = 2 * R (h-1) := by
      rw [mul_comm,R,R,← pow_succ,Nat.sub_add_cancel hp]
    rw [he,mul_div_assoc] at hv
    linarith
  intro z hz
  rw [hd,phi_truncate hz]
  have he : (∑ t ∈ range h, (z - R t / m k)) ≤
      ∑ t ∈ range (hingeCount k), max 0 (z - R t / m k) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ ↦
      le_max_left _ _))
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at he
  linarith

lemma price_maximum (hk : Space k X) (u : ℝ) (σ : Offset k) (r j : ℕ) (x : X) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ hingeCount k ∧
      p k u σ r j x ≤ 2 * (h * p k u σ r j x - Phi k (p k u σ r j x)) ∧
      ∀ y : X, h * p k u σ r j y - Phi k (p k u σ r j y) ≤
        h * p k u σ r j x - Phi k (p k u σ r j x) := by
  obtain ⟨h,hl,hu,hv,he⟩ := hinge_maximum (p_lower u σ r j x) (p_upper hk u σ r j x)
  exact ⟨h,hl,hu,hv,fun y ↦ he _ (p_upper hk u σ r j y).le⟩

end OnlineMetricMatching.SegmentGuides
