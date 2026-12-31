module

public import OnlineMetricMatching.TreeRule.ReplacementSchedule

/-!
# Combining children

The union of the child sets is a partial trace. Its shortfall is precisely
the sum of the positive parts of the child imbalances. The parent uses this identity to pay for
its own extra copies.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Function Finset
open scoped Classical

variable {X S I : Type} [Fintype S] [Fintype I] {n : ℕ}
  {u : Finset X} {v : S → X} {w : I → Finset X}

structure Split (u : Finset X) (w : I → Finset X) : Prop where
  inside : ∀ i, w i ⊆ u
  unique : ∀ i j x, x ∈ w i → x ∈ w j → i = j
  cover : ∀ x ∈ u, ∃ i, x ∈ w i

namespace Split

theorem indicator (h : Split u w) (y : X) :
    (∑ i, if y ∈ w i then 1 else 0 : ℕ) = if y ∈ u then 1 else 0 := by
  by_cases hy : y ∈ u
  · obtain ⟨j, hj⟩ := h.cover y hy
    rw [sum_eq_single j, ite_eq_left hj, ite_eq_left hy]
    · exact fun i _ hn ↦ ite_eq_right fun hi ↦ hn (h.unique i j y hi hj)
    · simp
  · rw [ite_eq_right hy]
    exact sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ hy (h.inside i hi)

theorem sum_demand (h : Split u w) (x : Fin n → X) :
    ∑ i, demand (w i) x = demand u x := by
  induction x using Fin.consInduction with
  | elim0 => simp [demand]
  | cons y x ih =>
    simp only [demand_push, sum_add_distrib, h.indicator, ih]

end Split

abbrev Process (v : S → X) (u : Finset X) := {V : Trace X S // Full v u V}

def merge (p : ∀ i, Process v (w i)) : Trace X S :=
  fun n x ↦ univ.biUnion fun i ↦ (p i).val n x

namespace Split
variable (h : Split u w) (p : ∀ i, Process v (w i))
include h

theorem disjoint (x : Fin n → X) : (↑(univ : Finset I) : Set I).PairwiseDisjoint
    (fun i ↦ (p i).val n x) := by
  intro i _ j _ hn
  exact Finset.disjoint_left.mpr fun s hs ht ↦ hn (h.unique i j (v s)
    (mem_pool.mp ((p i).property.inside _ hs)) (mem_pool.mp ((p j).property.inside _ ht)))

theorem card_merge (x : Fin n → X) :
    (merge p n x).card = ∑ i, ((p i).val n x).card :=
  card_biUnion (h.disjoint p x)

theorem partial_merge : Partial v u (merge p) where
  inside x := biUnion_subset.mpr fun i _ s hs ↦ mem_pool.mpr
    (h.inside i (mem_pool.mp ((p i).property.inside x hs)))
  small x := by
    rw [h.card_merge, ← h.sum_demand]
    exact sum_le_sum fun i _ ↦ (p i).property.small _
  mono x y := biUnion_mono fun i _ ↦ (p i).property.mono x y
  step x y := by
    rw [h.card_merge, h.card_merge, ← h.indicator, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ (p i).property.step _ _

/-- Final excess in the child cells. -/
def excess (v : S → X) (w : I → Finset X) (x : Fin n → X) : ℝ :=
  ∑ i, ((demand (w i) x - (pool v (w i)).card : ℕ) : ℝ)

theorem gap_eq (x : Fin n → X) :
    (h.partial_merge p).gap x = excess v w x := by
  rw [Partial.gap, h.card_merge, ← h.sum_demand, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib, excess]
  apply sum_congr rfl
  intro i _
  rw [(p i).property.size, ← Nat.cast_sub (min_le_left _ _)]
  congr 1
  omega

variable [MetricSpace X]

theorem spend_merge (x : Fin n → X) :
    spend v (merge p) x = ∑ i, spend v (p i).val x := by
  induction x using Fin.consInduction with
  | elim0 => simp [spend]
  | cons y x ih =>
    simp only [spend_push, sum_add_distrib, ih]
    congr 1
    have he {k : ℕ} (z : Fin k → X) : ∑ s ∈ merge p k z, dist y (v s) =
        ∑ i, ∑ s ∈ (p i).val k z, dist y (v s) := sum_biUnion (h.disjoint p z)
    have hd (V : Trace X S) (hm : V _ x ⊆ V _ (push y x)) :
        charge v y (V _ x) (V _ (push y x)) =
          (∑ s ∈ V _ (push y x), dist y (v s)) - ∑ s ∈ V _ x, dist y (v s) :=
      eq_sub_of_add_eq (sum_sdiff hm)
    rw [hd _ ((h.partial_merge p).mono _ _), he, he, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ (hd _ ((p i).property.mono _ _)).symm

end Split
end OnlineMetricMatching.Tree
