module

public import OnlineMetricMatching.GuideCosts.InfluenceWindow
public import OnlineMetricMatching.GuideCosts.PriceVariation

/-!
# Variation of the incidence weights

Sum over all guides before averaging over the residue. When the growth,
cut bit and segment number agree, only changed incidences matter. A cut in
the contributing window forces the common growth below the square of the
period, and every higher incidence agrees.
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

def total (k : ℕ) (f : Offset k → ℕ → ℝ) :=
  offsetMean k (fun s ↦ ∑ r ∈ guides k, f s r)

variable {f g : Offset k → ℕ → ℝ}

lemma mono (h : ∀ s r, f s r ≤ g s r) : total k f ≤ total k g :=
  mean_mono fun s ↦ sum_le_sum fun r _ ↦ h s r

lemma add (f g : Offset k → ℕ → ℝ) :
    total k (fun s r ↦ f s r + g s r) = total k f + total k g := by
  simp only [total,sum_add_distrib,mean_add]

lemma mul (v : ℝ) (f : Offset k → ℕ → ℝ) :
    total k (fun s r ↦ v * f s r) = v * total k f := by
  simp only [total,← mul_sum,mean_mul]

lemma mul_right (f : Offset k → ℕ → ℝ) (v : ℝ) :
    total k (fun s r ↦ f s r * v) = total k f * v := by
  simp only [mul_comm _ v,mul]

lemma sum_swap (k : ℕ) (S : Finset ℕ) (f : Offset k → ℕ → ℕ → ℝ) :
    total k (fun s r ↦ ∑ j ∈ S, f s r j) = ∑ j ∈ S, total k (fun s r ↦ f s r j) := by
  unfold total
  simp_rw [sum_comm (s := guides k) (t := S)]
  rw [mean_sum]

def active (k : ℕ) (u : ℝ) (j : ℕ) (x y : X) :=
  (window k j).filter fun c ↦ R c ≤ influence k u x y

private lemma no_incidence (hj : j ∈ levels k) (hc : c ∈ window k j)
    (ha : m k^2 ≤ a k u j x) (s : Offset k) (r : ℕ) : I k u s r c x = 0 := by
  have hp : protects k u c x :=
    ⟨j,hj,ha,(mem_filter.mp hc).2.2,(mem_filter.mp hc).2.1.trans (Nat.le_add_right _ _)⟩
  have hn : ¬cut k u s c x := fun h ↦ (mem_filter.mp h.1).2 hp
  simp [I,endpoint,hn,ind]

private lemma incidence_one (hj : j ∈ levels k) (ha : a k u j x = a k u j y)
    (s : Offset k) (r : ℕ) (hc : c ∈ window k j) :
    R j * (a k u j x * (m k ^ 2 * |R c / R j * I k u s r c x -
      R c / R j * I k u s r c y|)) ≤
    if R c ≤ influence k u x y then
      (m k^4 * R c) * (I k u s r c x + I k u s r c y) else 0 := by
  split
  · have hjp := R_pos j
    have hcp := R_pos c
    rcases le_total (m k^2) (a k u j x) with hb | hb
    · rw [no_incidence hj hc hb,no_incidence hj hc (hb.trans_eq ha)]
      simp
    rw [← mul_sub,abs_mul,abs_of_pos (div_pos hcp hjp)]
    have hd : |I k u s r c x - I k u s r c y| ≤ I k u s r c x + I k u s r c y := by
      simpa only [abs_of_nonneg (I_nn ..)] using abs_sub (I k u s r c x) (I k u s r c y)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hb
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity :
        0 ≤ R c / R j)) (sq_nonneg (m k))) (by positivity) (sq_nonneg _)) hjp.le).trans
    exact le_of_eq (by field_simp)
  · next h =>
    rw [I_agree s r (lt_of_not_ge h)]
    simp

lemma stable_amplitude (hj : j ∈ levels k) (ha : a k u j x = a k u j y)
    (s : Offset k) (r : ℕ) (hc : cut k u s j x ↔ cut k u s j y)
    (ho : ordinal k u s j x = ordinal k u s j y) :
    amplitude k u s r j x y ≤ ∑ c ∈ active k u j x y,
      (m k^4 * R c) * (I k u s r c x + I k u s r c y) := by
  have hg : group k u s j x = group k u s j y := by simp [group,index_eq ha,hc]
  rw [amplitude,ite_eq_left hg,p,p,← ha,← mul_sub,abs_mul,abs_of_pos (a_pos ..)]
  rw [w,w,ho,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    ← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (sq_nonneg _))
    (a_pos ..).le) (R_pos _).le).trans
  simp only [mul_sum,active,sum_filter]
  exact sum_le_sum fun _ ht ↦ incidence_one hj ha s r ht

lemma stable_total (hj : j ∈ levels k) (ha : a k u j x = a k u j y)
    (he : ∀ s, (cut k u s j x ↔ cut k u s j y) ∧ ordinal k u s j x = ordinal k u s j y) :
    total k (fun s r ↦ amplitude k u s r j x y) ≤ 8 * m k * budget k u j x y := by
  have hm := m_pos k
  apply (mono fun s r ↦ stable_amplitude hj ha s r (he s).1 (he s).2).trans
  rw [sum_swap]
  calc
    _ ≤ ∑ c ∈ active k u j x y, (4 * m k * m k^2) * R c := by
      refine sum_le_sum fun c _ ↦ ?_
      rw [mul,add]
      have h := add_le_add (I_mean (k := k) u c x) (I_mean (k := k) u c y)
      apply (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (R_pos c).le)).trans
      exact le_of_eq (by field_simp; ring)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc (4 * m k)]
      have h := budget_window (k := k) (u := u) (x := x) (y := y)
        (filter_subset (fun c ↦ R c ≤ influence k u x y) (window k j))
        (fun _ hc ↦ (mem_filter.mp hc).2)
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * m k)).trans
        (le_of_eq (by ring))

end Spatial

end OnlineMetricMatching.SegmentGuides
