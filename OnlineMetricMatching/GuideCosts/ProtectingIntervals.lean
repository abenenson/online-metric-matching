module

public import OnlineMetricMatching.GuideCosts.EndpointWeights

/-!
# Right ends of protecting intervals

The largest end caused by a change in growth class is measured in radius
units. Each such radius times the squared period is controlled by a single
summand of the total variation. A zero maximum needs no separate convention.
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


lemma R_mono : StrictMono R :=
  fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h

lemma T_nn (k : ℕ) (u : ℝ) (x y : X) : 0 ≤ T k u x y :=
  sum_nonneg fun j _ ↦ mul_nonneg (R_pos j).le (abs_nonneg _)

lemma index_eq (h : a k u j x = a k u j y) : index k u j x = index k u j y :=
  R_mono.injective h

lemma growth_gap (h : a k u j x ≠ a k u j y) :
    max (a k u j x) (a k u j y) ≤ 2 * |a k u j x - a k u j y| := by
  have aux {a b : ℕ} (he : a < b) : 2 * R a ≤ R b := by
    rw [mul_comm,show R a * 2 = R (a+1) from (pow_succ (2:ℝ) a).symm]
    exact R_mono.monotone he
  unfold a at *
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [max_eq_right h'.le,abs_of_neg (sub_neg.mpr h')]
    have hh := aux (R_mono.lt_iff_lt.mp h')
    unfold R at hh
    linarith
  · rw [max_eq_left h'.le,abs_of_pos (sub_pos.mpr h')]
    have hh := aux (R_mono.lt_iff_lt.mp h')
    unfold R at hh
    linarith

lemma changed_le (hj : j ∈ Scales.levels k) (h : a k u j x ≠ a k u j y) :
    R j * max (a k u j x) (a k u j y) ≤ 2 * T k u x y := by
  have ht : R j * |a k u j x - a k u j y| ≤ T k u x y :=
    single_le_sum (fun i _ ↦ mul_nonneg (R_pos i).le (abs_nonneg (a k u i x - a k u i y))) hj
  linarith [mul_le_mul_of_nonneg_left (growth_gap h) (R_pos j).le]

lemma top_radius (h : m k ^ 2 ≤ a k u j x) :
    m k ^ 2 * R (top k u j x) = R j * a k u j x := by
  rw [m_pow,← pow_mul,mul_comm (ell k)] at h ⊢
  have he : 2 * ell k ≤ index k u j x := R_mono.le_iff_le.mp h
  unfold top R a
  rw [← pow_add,← pow_add,show 2 * ell k + (j + (index k u j x - 2 * ell k)) =
    j + index k u j x by omega]

def endRadius (k : ℕ) (u : ℝ) (j : ℕ) (x : X) :=
  if m k^2 ≤ a k u j x then (2:ℕ)^top k u j x else 0

lemma end_le (k : ℕ) (u : ℝ) (j : ℕ) (x : X) :
    m k ^ 2 * endRadius k u j x ≤ R j * a k u j x := by
  unfold endRadius
  split
  · next h => simpa [R] using (top_radius h).le
  · simpa using mul_nonneg (R_pos j).le (a_pos k u j x).le

lemma influence_nn (k : ℕ) (u : ℝ) (x y : X) : 0 ≤ influence k u x y := Nat.cast_nonneg _

lemma influence_symm (k : ℕ) (u : ℝ) (x y : X) :
    influence k u x y = influence k u y x := by
  unfold influence
  simp only [ne_comm,max_comm]

lemma influence_le (k : ℕ) (u : ℝ) (x y : X) :
    m k ^ 2 * influence k u x y ≤ 2 * T k u x y := by
  have hn : (Scales.levels k).Nonempty := ⟨0,by simp [Scales.levels]⟩
  unfold influence
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (Scales.levels k) hn (fun j ↦
    if a k u j x ≠ a k u j y then max (endRadius k u j x) (endRadius k u j y) else 0)
  unfold endRadius at he
  rw [he]
  split
  · next h =>
    apply le_trans _ (changed_le hj h)
    rw [Nat.cast_max,mul_max_of_nonneg _ _ (sq_nonneg _),mul_max_of_nonneg _ _ (R_pos j).le]
    exact max_le_max (end_le ..) (end_le ..)
  · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (T_nn k u x y)

lemma le_influence (hj : j ∈ Scales.levels k) (h : a k u j x ≠ a k u j y)
    (ha : m k^2 ≤ a k u j x) : R (top k u j x) ≤ influence k u x y := by
  have he := Finset.le_sup (s := Scales.levels k) (f := fun j ↦
    if a k u j x ≠ a k u j y then max (endRadius k u j x) (endRadius k u j y) else 0) hj
  rw [ite_eq_left h] at he
  have ht := (le_max_left _ _).trans he
  rw [endRadius,ite_eq_left ha] at ht
  unfold R influence
  unfold endRadius at ht
  exact_mod_cast ht

end OnlineMetricMatching.SegmentGuides
