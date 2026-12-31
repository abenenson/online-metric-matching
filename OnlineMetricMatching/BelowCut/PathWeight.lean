module

public import OnlineMetricMatching.BelowCut.RecordedSplits

/-!
# The cost below a recorded cut

At any lower split, each site in the child that recorded the cut has
limited growth. Bound the branching in that whole subtree, then compare
the tree rule’s weight with the weight used to charge a segment.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

lemma below_growth (hc : cut k u σ c x) (hj : j < c) :
    a k u j x ≤ 2^(c-j) * m k^2 := by
  have ht := (mem_Icc.mp (mem_filter.mp hc.1).1).2
  by_cases ha : m k ^ 2 ≤ a k u j x
  · have h : top k u j x < c := by
      by_contra! h
      exact (mem_filter.mp hc.1).2 ⟨j,mem_range.mpr (by omega),ha,by omega,h⟩
    unfold top at h
    rw [a,m_pow,← pow_mul,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  exact (not_le.mp ha).le.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))

def pathLoss (k : ℕ) := 20 * decayLoss k ^ 2

lemma path_nn (k : ℕ) : 0 ≤ pathLoss k := by unfold pathLoss; positivity

lemma tree_path (hk : Space k X) (g : Geometry k u σ N z) (hc : cut k u σ c x) :
    ∑ j ∈ range c, 2^j * (tree g).weight j ((tree g).cell (j+1) x) ≤
      pathLoss k * (m k ^ 2 * R c) := by
  have hL := (mem_Icc.mp (mem_filter.mp hc.1).1).2
  have hm := m_ge k
  have hv : 1 ≤ 10 * m k ^ 2 := by nlinarith
  apply le_trans _ (show decayLoss k * (decayLoss k * (2 * (10 * m k ^ 2))) * 2^c =
    pathLoss k * (m k ^ 2 * R c) by unfold pathLoss R; ring).le
  refine path_bound hk hv (Nat.le_succ_of_le hL) x ?_
  intro i hi y hy
  rw [show (2:ℝ)^(c-i) * (10 * m k^2) = 10 * (2^(c-i) * m k^2) by ring]
  refine g.degree i (hi.le.trans hL) y _ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm)) ?_
  intro t ht
  have hh : t ∈ (tree g).cell c x := by
    rw [← (tree g).same _ _ _ hy]
    exact (tree g).nested (Nat.le_succ_of_le hL) hi y ht
  exact below_growth ((cut_eq hh (mem_range.mpr (by omega))).mp hc) hi

lemma weight_comparison (g : Geometry k u σ N z) (j : ℕ) (x : X) :
    W k u σ N z j x ≤ 100 * log (K k) *
      (2^j * (tree g).weight j ((tree g).cell (j+1) x)) := by
  rw [weight_series,mul_left_comm,W,R]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_one,mul_sum]
  have hl := large_rate k
  refine add_le_add (by linarith) (sum_le_sum fun t _ ↦ ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold decay; positivity)
  let n := ((tree g).below (j+1-t) ((tree g).cell (j+1) x)).card
  have hn : 1 ≤ n := by exact_mod_cast below_pos (tree g) (j+1) (j+1-t) x
  have hp : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  change 100 * log (K k) + 2 * log n ≤ 100 * log (K k) * (1 + log n)
  nlinarith

theorem sum_weight_below_cut_le (hk : Space k X) (g : Geometry k u σ N z) :
    PathWeightBound k u σ N z (100 * log (K k) * pathLoss k) := by
  intro c _ x hc
  apply (sum_le_sum (fun j _ ↦ weight_comparison g j x)).trans
  rw [← mul_sum]
  have := large_rate k
  apply (mul_le_mul_of_nonneg_left (tree_path hk g hc) (by positivity)).trans_eq
  ring

theorem below_cut (hk : Space k X) (hn : Valid k u σ N) (z : Colors) :
    PathWeightBound k u σ N z (100 * log (K k) * pathLoss k) :=
  sum_weight_below_cut_le hk (geometry hk hn z)

end OnlineMetricMatching.SegmentGuides.Online
