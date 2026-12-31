module

public import OnlineMetricMatching.RunningTime.UniformCoins.OccupiedTree

/-!
# Expected tree cost on a rectangular tape

Resampling the current layer fixes all child traces. Its conditional cost
then uses only the order of the current prices, whose integral agrees with
the order lottery. Summing the child costs proves the same weighted excess
bound on the continuous tape, including the empty tree.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace PrivateTree
open OnlineMetricMatching.Tree
variable {X S : Type} [Fintype X] [Fintype S] {T n : ℕ}
  {H : Hierarchy X} {v : S → X} {j l : ℕ} {u : Finset X}

variable (e : Slots H T) (v : S → X) [MetricSpace X] {A : ℝ}

lemma local_spend (ha : 0 ≤ A) (hd : H.Diameters A) (hj : j ≤ H.J) (hu : H.Node (j+1) u)
    (ω : Tape T) (x : Fin n → X) :
    (∫ z, spend v (occupy e v (splice (layer e j) ω z) (j+1)
      (Nat.succ_le_succ hj) u hu).val x ∂tapeLaw T) ≤
    (∑ i : H.below j u, spend v (occupy e v ω j (Nat.le_succ_of_le hj)
      (H.children j u i) (child_node H i)).val x) +
      4 * (A * 2 ^ j) * H.weight j u * H.excess v x j u := by
  let q := fun i : H.below j u ↦
    occupy e v ω j (Nat.le_succ_of_le hj) (H.children j u i) (child_node H i)
  let hs := H.split hj hu
  let f := fun p ↦ spend v (complete hs q p).val x
  have he (z : Tape T) : occupy e v (splice (layer e j) ω z) (j+1)
      (Nat.succ_le_succ hj) u hu = complete hs q (prices e v hj hu z) := by
    rw [occupy,prices_splice]
    congr 1
    funext i
    exact occupy_splice e v _ _ _ _
  simp_rw [he]
  have hm := privateBlock_mean (H.plan v hu) (addr e v hj hu) f (by
    intro p r hr
    unfold f
    rw [complete_eq _ _ hr])
  apply hm.le.trans
  have hb := local_bound (hs.partial_merge q) (H.geometry v ha hd hj hu) x
  rw [hs.gap_eq,hs.spend_merge] at hb
  exact hb

theorem subtree (ha : 0 ≤ A) (hd : H.Diameters A) (hl : l ≤ H.J+1)
    (hu : H.Node l u) (x : Fin n → X) :
    (∫ ω, spend v (occupy e v ω l hl u hu).val x ∂tapeLaw T) ≤ 4 * A * H.bill v x l u := by
  induction l generalizing u with
  | zero =>
    have hs (y) (hy : y ∈ u) (z) (hz : z ∈ u) : y = z := by
      obtain ⟨a,rfl⟩ := hu
      rw [H.bottom,mem_singleton] at hy hz
      exact hy.trans hz.symm
    have hc := leaf_cost (v := v) hs x
    simp [Lottery.mean,leaf] at hc
    simp [occupy,Hierarchy.bill,Hierarchy.nodeSum]
    exact (hc.resolve_left (fun he ↦ by
      apply Finset.Nonempty.ne_empty _ he
      exact ⟨(),mem_univ _⟩)).le

  | succ j ih =>
    have hj := Nat.le_of_succ_le_succ hl
    let f := fun (i : H.below j u) (ω : Tape T) ↦ spend v
      (occupy e v ω j (Nat.le_of_succ_le hl) (H.children j u i) (child_node H i)).val x
    have hi (i : H.below j u) : Integrable (f i) (tapeLaw T) :=
      integrable_occupy e v _ (child_node H i) (fun q ↦ spend v q.val x)
    have ht := integrable_occupy e v hl hu (fun q ↦ spend v q.val x)
    rw [integrate_splice (layer e j) ht]
    have hm := splice_law (layer e j)
    have hp := (show Integrable _ _ from hm.map_eq.symm ▸ ht).comp_measurable hm.measurable
    have hz := integrable_finsetSum univ (fun i _ ↦ hi i)
    apply (integral_mono hp.integral_prod_left (hz.add (integrable_const _))
      (fun ω ↦ local_spend e v ha hd hj hu ω x)).trans
    simp only [Pi.add_apply]
    rw [integral_add hz (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_finsetSum _ (fun i _ ↦ hi i)]
    apply (add_le_add (sum_le_sum (s := univ) fun i _ ↦
      ih (Nat.le_of_succ_le hl) (child_node H i)) le_rfl).trans
    rw [← mul_sum]
    unfold Hierarchy.bill
    conv_rhs => rw [Hierarchy.nodeSum]
    exact le_of_eq (by unfold Hierarchy.children; ring)

def policy (ω : Tape T) : Rule X S :=
  if hu : H.Node (H.J+1) univ then (occupy e v ω _ le_rfl _ hu).rule
  else ((leaf v univ).draw ()).rule

theorem tree_cost (ha : 0 ≤ A) (hd : H.Diameters A) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    (∫ ω, cost v x ((policy e v ω).run x h) ∂tapeLaw T) ≤ 4 * A * H.bill v x (H.J+1) univ := by
  by_cases hu : H.Node (H.J+1) univ
  · simp only [policy,dite_eq_left hu,Process.cost_rule]
    exact subtree e v ha hd le_rfl hu x
  have hn : n = 0 := by
    by_contra hne
    exact hu ⟨x ⟨0,Nat.pos_of_ne_zero hne⟩,H.top _⟩
  subst n
  have ht : IsEmpty ↥(H.below H.J univ) := by
    constructor
    intro i
    obtain ⟨y,_,_⟩ := mem_image.mp i.property
    exact hu ⟨y,H.top y⟩
  rw [Hierarchy.bill,Hierarchy.nodeSum,Hierarchy.excess,Split.excess]
  simp [cost]

omit [MetricSpace X] in
lemma policy_eq (ω z : Tape T) (he : ∀ a, ω (e.positions a) = z (e.positions a)) :
    policy e v ω = policy e v z := by
  unfold policy
  split_ifs with hu
  · apply congrArg Process.rule
    apply occupy_eq
    intro i _ w
    unfold codes
    split_ifs
    · unfold prices
      apply congrArg Tree.code
      apply congrArg (H.plan v _).price
      funext a
      exact congrArg (uniformToCoin _) (he _)
    rfl
  rfl

omit [MetricSpace X] in
theorem policy_integrable (f : Rule X S → ℝ) :
    Integrable (fun ω ↦ f (policy e v ω)) (tapeLaw T) := by
  by_cases hu : H.Node (H.J+1) univ
  · simp only [policy,dite_eq_left hu]
    exact integrable_occupy e v _ hu (fun q ↦ f q.rule)
  simp only [policy,dite_eq_right hu]
  exact integrable_const _

end PrivateTree

end OnlineMetricMatching.RunningTime
