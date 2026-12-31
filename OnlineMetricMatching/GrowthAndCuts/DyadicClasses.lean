module

public import OnlineMetricMatching.GrowthAndCuts.BallGrowth

/-!
# Passing powers and the growth profile

Taking the greatest passing exponent retains a dyadic lower bound at the
site itself. Any passing power also has a nearby witness, which gives
an upper bound by the larger growth window.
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


lemma a_ge (k : ℕ) (u : ℝ) (j : ℕ) (x : X) : 1 ≤ a k u j x :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma a_pos (k : ℕ) (u : ℝ) (j : ℕ) (x : X) : 0 < a k u j x :=
  zero_lt_one.trans_le (a_ge ..)

lemma pass_self (u : ℝ) (hg : 2^b ≤ G 6 j x) : pass u j b x := by
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,hg⟩,?_⟩
  rw [dist_self]
  exact div_nonneg (mul_nonneg (R_pos _).le (le_max_left ..)) (by norm_num)

lemma index_mem (k : ℕ) (u : ℝ) (j : ℕ) (x : X) : index k u j x ∈ passing k u j x := by
  have hn : (passing k u j x).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),pass_self u ?_⟩⟩
    have := G_lower 6 j x
    norm_num at *
    linarith
  obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_sup (passing k u j x) hn id
  rw [index,he]
  exact hb

lemma index_class (k : ℕ) (u : ℝ) (j : ℕ) (x : X) : index k u j x ∈ classes k :=
  (mem_filter.mp (index_mem k u j x)).1

lemma pass_growth (h : pass u j b x) : 2^b ≤ G 7 j x := by
  obtain ⟨y,hy,hd⟩ := h
  have hc : clamp u ≤ 1 := max_le zero_le_one (min_le_left ..)
  exact ((mem_filter.mp hy).2).trans
    (G_shift (hd.trans (by nlinarith [R_pos j])))

lemma a_upper (k : ℕ) (u : ℝ) (j : ℕ) (x : X) : a k u j x ≤ G 7 j x :=
  pass_growth (mem_filter.mp (index_mem k u j x)).2

lemma a_bound (hk : Space k X) (u : ℝ) (j : ℕ) (x : X) : a k u j x ≤ 2 * K k := by
  apply (a_upper ..).trans
  unfold K
  have := G_upper hk 7 j x
  push_cast at this
  linarith [Nat.cast_nonneg (α := ℝ) (bits k)]

lemma a_lower (hk : Space k X) (u : ℝ) (j : ℕ) (x : X) : G 6 j x ≤ 2 * a k u j x := by
  have hl : 1 ≤ G 6 j x := by have := G_lower 6 j x; norm_num at this; linarith
  have hu : G 6 j x ≤ ((12 + bits k : ℕ) : ℝ) := by
    push_cast
    have := G_upper hk 6 j x
    push_cast at this
    linarith
  obtain ⟨b,hb,h₁,h₂⟩ := Scales.dyadic_bracket hl hu
  have ht : b ∈ passing k u j x := mem_filter.mpr ⟨hb,pass_self u h₁⟩
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Finset.le_sup (f := id) ht)) (by norm_num))

lemma a_sum (hk : Space k X) (u : ℝ) (x : X) :
    (∑ j ∈ levels k, a k u j x) ≤ 70 * K k :=
  (sum_le_sum fun j _ ↦ a_upper k u j x).trans (G_sum hk 7 le_rfl x)

lemma classes_bound (k : ℕ) : ((classes k).card : ℝ) ≤ 4 * (1 + log (K k)) := by
  have hn : 1 ≤ 12 + bits k := by omega
  have h₁ := bits_upper hn
  have h₂ := log_le_log (by positivity : (0:ℝ) < ((12 + bits k : ℕ) : ℝ))
    (show ((12 + bits k : ℕ) : ℝ) ≤ 2 * K k by unfold K; push_cast; linarith)
  rw [log_mul (by norm_num) (K_pos k).ne'] at h₂
  have hl := log_nonneg (by linarith [K_ge k] : 1 ≤ K k)
  have ht := (lt_div_iff₀ Scales.log2_pos).mp
    (show (bits (12 + bits k) : ℝ) - 1 < _ / log 2 from sub_lt_iff_lt_add.mpr h₁)
  rw [classes,card_range]
  push_cast
  nlinarith [log_two_gt_d9,log_two_lt_d9,Nat.cast_nonneg (α := ℝ) (bits (12 + bits k))]

lemma guide_count (hk : 1 ≤ k) : ((guides k).card : ℝ) ≤ 6 * m k^2 := by
  have hm := m_pos k
  have hu : (L k : ℝ) / m k ≤ 4 * m k^2 := by
    rw [div_le_iff₀ hm]
    linarith [L_bound hk,(cube k).1]
  rw [guides,Nat.card_Icc,Nat.add_sub_cancel]
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (L k : ℝ) / m k),one_le_pow₀ (n := 2) (m_ge k)]

end OnlineMetricMatching.SegmentGuides
