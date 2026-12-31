module

public import OnlineMetricMatching.BelowCut.DescendantCounts

/-!
# Tree service at the segment rate

The tree rule pays a smaller rate at every depth. Reindexing its
partition depths and comparing rates bounds expected cost by weighted excess.
The reference injection argument also uses the smaller rate directly.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable {H : Tree.Hierarchy X}

lemma large_rate (k : ℕ) : 1 ≤ log (K k) := by
  rw [← exp_le_exp,exp_log (by unfold K; positivity)]
  unfold K
  linarith [exp_one_lt_d9,Nat.cast_nonneg (α := ℝ) (bits k)]

omit [MetricSpace X] in
lemma weight_le (k : ℕ) (H : Tree.Hierarchy X) (j : ℕ) (v : Finset X) :
    2 ^ j * H.weight j v ≤ treeWeight k H j v := by
  unfold treeWeight R Tree.Hierarchy.weight
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add le_rfl (sum_le_sum fun d _ ↦ ?_)
  rw [one_div,inv_pow,decay,Nat.cast_add,Nat.cast_one,
    show (d.val : ℝ)+1+1 = d.val+2 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Tree.rate rate
  have hn (n : ℕ) : 0 ≤ log n := by
    cases n with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  linarith [large_rate k,hn (H.count j v d)]

variable [Fintype S]

omit [MetricSpace X] in
lemma bill_le (k : ℕ) (H : Tree.Hierarchy X) (v : S → X) {b : ℕ} (x : Fin b → X)
    (l : ℕ) (w : Finset X) :
    H.bill v x l w ≤ H.nodeSum (fun j a ↦ treeWeight k H j a * H.excess v x j a) l w := by
  unfold Tree.Hierarchy.bill
  induction l generalizing w with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Tree.Hierarchy.nodeSum,Tree.Hierarchy.nodeSum]
    exact add_le_add (mul_le_mul_of_nonneg_right (weight_le k H l w)
      (by unfold Tree.Hierarchy.excess Tree.Split.excess; positivity)) (sum_le_sum fun i _ ↦ ih _)

theorem tree_cost_le (k : ℕ) (v : S → X) (hd : H.Diameters 8) : TreeCostBound k H v 32 := by
  obtain ⟨P,hP⟩ := H.tree_rule v (by norm_num) hd
  refine ⟨P,fun x h ↦ (hP x h).trans ?_⟩
  rw [show (4:ℝ)*8 = 32 by norm_num]
  exact mul_le_mul_of_nonneg_left (bill_le ..) (by norm_num)

end OnlineMetricMatching.SegmentGuides
