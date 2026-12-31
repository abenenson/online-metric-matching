module

public import OnlineMetricMatching.TreeRule.Hierarchy
public import OnlineMetricMatching.TreeRule.RootAssignment

/-!
# The tree rule

For a fixed hierarchy, draw all private orders independently before the first
request. The cost bound holds for every fixed history. The sum is indexed by
internal nodes, each at the height immediately before its split. The level expansion regroups
this sum to compare with a reference matching.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree.Hierarchy
open Finset Function
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] (H : Hierarchy X) (v : S → X)
  {n : ℕ}

/-- The number b(u) in the local cost bound. -/
def excess (x : Fin n → X) (j : ℕ) (u : Finset X) :=
  Split.excess v (H.children j u) x

/-- Sum over all internal nodes in a subtree, visiting each node once. -/
def nodeSum (f : ℕ → Finset X → ℝ) : ℕ → Finset X → ℝ
  | 0, _ => 0
  | j + 1, u => f j u + ∑ i : H.below j u, nodeSum f j i.val

/-- Weighted excess at all split nodes. -/
def bill (x : Fin n → X) :=
  H.nodeSum (fun j u ↦ 2 ^ j * H.weight j u * H.excess v x j u)

variable [MetricSpace X] {A : ℝ}

/-- Simultaneous bound on every history for a single lottery at a node.
Histories may outlast local capacity. Charges cease at saturation. -/
theorem subtree (ha : 0 ≤ A) (hd : H.Diameters A) (l : ℕ) (hl : l ≤ H.J + 1)
    (u : Finset X) (hu : H.Node l u) :
    ∃ p : Lottery (Process v u), ∀ {n : ℕ} (x : Fin n → X),
      p.mean (fun q ↦ spend v q.val x) ≤ 4 * A * H.bill v x l u := by
  induction l generalizing u with
  | zero =>
    refine ⟨leaf v u, ?_⟩
    intro n x
    have hs (y) (hy : y ∈ u) (z) (hz : z ∈ u) : y = z := by
      obtain ⟨a, rfl⟩ := hu
      rw [H.bottom, mem_singleton] at hy hz
      exact hy.trans hz.symm
    rw [leaf_cost hs, bill, nodeSum, mul_zero]
  | succ j ih =>
    have hj := Nat.le_of_succ_le_succ hl
    have hs := H.split hj hu
    have hg := H.geometry v ha hd hj hu
    have hc (i : H.below j u) : H.Node j (H.children j u i) := by
      obtain ⟨x, _, hx⟩ := mem_image.mp i.property
      exact ⟨x, hx⟩
    choose p hp using fun i ↦ ih (Nat.le_of_succ_le hl) _ (hc i)
    refine ⟨parent hs (H.plan v hu) p, ?_⟩
    intro n x
    apply (parent_bound hs hg p x).trans
    apply (add_le_add (sum_le_sum fun i _ ↦ hp i x) le_rfl).trans
    change (∑ i : H.below j u, 4 * A * H.bill v x j i.val) +
      4 * (A * 2 ^ j) * H.weight j u * H.excess v x j u ≤ _
    rw [← mul_sum]
    unfold bill
    conv_rhs => rw [nodeSum]
    exact le_of_eq (by ring)

/-- One lottery for the entire hierarchy bounds expected cost by four times the
diameter factor times the weighted excess bill, for every fixed request sequence. -/
theorem tree_rule (ha : 0 ≤ A) (hd : H.Diameters A) :
    ∃ p : Algorithm X S, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
      expected v p x h ≤ 4 * A * H.bill v x (H.J + 1) univ := by
  rcases isEmpty_or_nonempty X with he|hy
  · refine ⟨(leaf v univ).map Process.rule, ?_⟩
    intro n x h
    have hn : n = 0 := by
      by_contra hn
      exact isEmptyElim (x ⟨0, Nat.pos_of_ne_zero hn⟩)
    subst n
    have ht : IsEmpty ↥(H.below H.J univ) :=
      ⟨fun i ↦ by have := i.property; simp [below] at this⟩
    rw [bill, nodeSum, excess, Split.excess]
    simp [expected, Lottery.mean, cost]
  · obtain ⟨y⟩ := hy
    obtain ⟨p, hp⟩ := H.subtree v ha hd _ le_rfl univ ⟨y, H.top y⟩
    refine ⟨p.map Process.rule, ?_⟩
    intro n x h
    change p.mean (fun q ↦ cost v x (q.rule.run x h)) ≤ _
    simp only [Process.cost_rule]
    exact hp x

end OnlineMetricMatching.Tree.Hierarchy
