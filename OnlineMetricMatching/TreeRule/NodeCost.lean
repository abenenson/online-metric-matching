module

public import OnlineMetricMatching.TreeRule.ChildUnion

/-!
# One step of the tree rule

The union of child sets fixes a schedule before the parent draws its order.
The parent adds at most four times diameter scale times weight times excess
to the sum of the children's expected costs. The recursive construction applies this step at
each internal node.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching

namespace Lottery
open Finset
variable {α β γ : Type}

def combine (p : Lottery α) (q : Lottery β) (f : α → β → γ) : Lottery γ where
  Coin := p.Coin × q.Coin
  draw x := f (p.draw x.1) (q.draw x.2)
  prob x := p.prob x.1 * q.prob x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, q.total, p.total]

theorem mean_combine (p : Lottery α) (q : Lottery β) (f : α → β → γ) (g : γ → ℝ) :
    (p.combine q f).mean g = p.mean fun a ↦ q.mean fun b ↦ g (f a b) := by
  change (∑ i : p.Coin × q.Coin, p.prob i.1 * q.prob i.2 * g (f (p.draw i.1) (q.draw i.2))) = _
  rw [Fintype.sum_prod_type]
  simp [mean, mul_sum, mul_assoc]

end Lottery

namespace Tree
open Finset Function
open scoped Classical
variable {X S I : Type} [MetricSpace X] [Fintype S] [Fintype I] {n m : ℕ}
  {u : Finset X} {v : S → X} {w : I → Finset X} {D : ℝ} {V : Trace X S}

/-- Geometric data needed to price the gains of a node. -/
structure Geometry (v : S → X) (u : Finset X) (D : ℝ) (P : Plan S m) : Prop where
  nonneg : 0 ≤ D
  diam : ∀ x ∈ u, ∀ y ∈ u, dist x y ≤ D
  sep : ∀ s ∈ pool v u, ∀ i ∈ pool v u,
    dist (v s) (v i) ≤ ∑ d, D * (1 / 2 : ℝ) ^ d.val * P.cross d s i

theorem local_bound (h : Partial v u V) {P : Plan S m} (g : Geometry v u D P)
    (x : Fin n → X) :
    P.lottery.mean (fun p ↦ spend v (h.complete p) x) ≤
      spend v V x + 4 * D * P.weight * h.gap x := by
  obtain ⟨r, a, ha, hb, hc⟩ := h.schedule g.nonneg g.diam x
  have ht : Plan.Budget a (h.gap x) := fun p hp ↦
    (hb p hp).trans (add_le_of_nonpos_right ((h.task x).extra_nonpos fun i ↦ (hp i).2))
  have hg (i : Fin r) (s : S) (hs : s ∈ (a i).pool) :=
    g.sep (a i).s ((ha i) ▸ (a i).mem) s ((ha i) ▸ hs)
  apply (P.lottery.mono hc).trans
  rw [Lottery.add, Lottery.const]
  have hm := h.gap_nonneg x
  linarith [P.replacement_bound a v ht hm g.nonneg hg, mul_nonneg g.nonneg hm]

/-- Join independent subtree policies with the node's independent price order. -/
def parent (h : Split u w) (P : Plan S m) (p : ∀ i, Lottery (Process v (w i))) :
    Lottery (Process v u) :=
  (Lottery.joint p).combine P.lottery fun q r ↦
    ⟨(h.partial_merge q).complete r, (h.partial_merge q).full r⟩

theorem parent_bound (h : Split u w) {P : Plan S m} (g : Geometry v u D P)
    (p : ∀ i, Lottery (Process v (w i))) (x : Fin n → X) :
    (parent h P p).mean (fun r ↦ spend v r.val x) ≤
      (∑ i, (p i).mean fun r ↦ spend v r.val x) + 4 * D * P.weight * Split.excess v w x := by
  rw [parent, Lottery.mean_combine]
  calc
    _ ≤ (Lottery.joint p).mean (fun q ↦ (∑ i, spend v (q i).val x) +
        4 * D * P.weight * Split.excess v w x) := by
      apply Lottery.mono
      intro q
      rw [← h.gap_eq q x, ← h.spend_merge q x]
      exact local_bound (h.partial_merge q) g x
    _ = _ := by
      rw [Lottery.add, Lottery.const, Lottery.mean_sum]
      congr 1
      exact sum_congr rfl fun i _ ↦ Lottery.marginal p i (fun r ↦ spend v r.val x)

omit [MetricSpace X] in
theorem empty_partial (v : S → X) (u : Finset X) :
    Partial v u (fun _ _ ↦ ∅) where
  inside _ := empty_subset _
  small _ := by simp
  mono _ _ := Subset.rfl
  step _ _ := by simp

/-- At leaves the tie order alone picks copies. -/
def leaf (v : S → X) (u : Finset X) : Lottery (Process v u) where
  Coin := Unit
  prob _ := 1
  nonneg _ := zero_le_one
  total := by simp
  draw _ := ⟨_, (empty_partial v u).full (fun _ ↦ 0)⟩

theorem leaf_cost (h : ∀ x ∈ u, ∀ y ∈ u, x = y) (x : Fin n → X) :
    (leaf v u).mean (fun r ↦ spend v r.val x) = 0 := by
  suffices ∀ q : Process v u, spend v q.val x = 0 by simp [Lottery.mean, this]
  intro q
  induction x using Fin.consInduction with
  | elim0 => rfl
  | cons y x ih =>
    rw [spend_push, ih, zero_add]
    by_cases hy : y ∈ u
    · apply sum_eq_zero
      intro i hi
      exact dist_eq_zero.mpr (h _ hy _ (mem_pool.mp
        (q.property.inside _ (mem_sdiff.mp hi).1)))
    · have he := eq_of_subset_of_card_le (q.property.mono x y)
        (by simpa [hy] using q.property.step x y)
      rw [← he]
      simp [charge]

end Tree
end OnlineMetricMatching
