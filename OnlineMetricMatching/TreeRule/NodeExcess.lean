module

public import OnlineMetricMatching.TreeRule.SplitLevels

/-!
# Charging a node's excess to an injection

Each node can use a different reference assignment, provided one injection covers
that whole node. The redirection argument takes this injection from the guide for
the segment containing the node.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function
open scoped Classical
variable {X S : Type} [Fintype S] {n : ℕ}

theorem demand_sum (u : Finset X) (x : Fin n → X) :
    demand u x = ∑ i, if x i ∈ u then 1 else 0 := by
  induction x using Fin.consInduction with
  | elim0 => simp [demand]
  | cons y x ih =>
    rw [demand_push, ih, Fin.sum_univ_succ, add_comm]
    simp

theorem overflow (v : S → X) (u : Finset X) (x : Fin n → X) {a : Fin n → S}
    (ha : Injective a) :
    demand u x - (pool v u).card ≤ ∑ i, if x i ∈ u ∧ v (a i) ∉ u then 1 else 0 := by
  have hc : ∑ i, (if v (a i) ∈ u then 1 else 0 : ℕ) ≤ (pool v u).card := by
    rw [← card_filter]
    exact card_le_card_of_injOn a (fun i hi ↦ mem_pool.mpr (mem_filter.mp hi).2) ha.injOn
  rw [Nat.sub_le_iff_le_add, demand_sum]
  apply le_trans _ (Nat.add_le_add_left hc _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> grind

namespace Hierarchy
variable [Fintype X] (H : Hierarchy X) (v : S → X)
  {j : ℕ} {u : Finset X} (x : Fin n → X) {a : Fin n → S}

def cut (j : ℕ) (x y : X) : ℝ := if H.cell j x = H.cell j y then 0 else 1

theorem cut_nonneg (j : ℕ) (x y : X) : 0 ≤ H.cut j x y := by
  unfold cut; split <;> norm_num

theorem excess_le (hj : j ≤ H.J) (hu : H.Node (j + 1) u) (ha : Injective a) :
    H.excess v x j u ≤ ∑ r, if x r ∈ u then H.cut j (x r) (v (a r)) else 0 := by
  let w := H.children j u
  have hs := H.split hj hu
  unfold excess Split.excess
  have hf (i : H.below j u) := overflow v (w i) x ha
  calc
    _ ≤ ∑ i : H.below j u, ∑ r, if x r ∈ w i ∧ v (a r) ∉ w i then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (Nat.cast_le.mpr (hf i) : (_ : ℝ) ≤ _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro r _
      by_cases hr : x r ∈ u
      · obtain ⟨i, hi⟩ := hs.cover _ hr
        rw [ite_eq_left hr, sum_eq_single i]
        · have he : H.cell j (x r) = w i := by
            obtain ⟨s, _, he⟩ := mem_image.mp i.property
            exact H.cell_eq ⟨s, he⟩ hi
          rw [cut, he]
          by_cases ht : w i = H.cell j (v (a r))
          · simp [ht, H.mem]
          · rw [ite_eq_right ht]; split <;> norm_num
        · intro k _ hk
          exact ite_eq_right fun h ↦ hk (hs.unique k i _ h.1 hi)
        · simp
      · rw [ite_eq_right hr, sum_eq_zero]
        · intro i _
          exact ite_eq_right fun e ↦ hr (hs.inside i e.1)

theorem level_excess (hj : j ≤ H.J) (ha : Injective a) :
    ∑ u ∈ H.below (j + 1) univ, H.excess v x j u ≤
      ∑ r, H.cut j (x r) (v (a r)) := by
  calc
    _ ≤ ∑ u ∈ H.below (j + 1) univ,
        ∑ r, if x r ∈ u then H.cut j (x r) (v (a r)) else 0 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨s, _, he⟩ := mem_image.mp hu
      exact H.excess_le v x hj ⟨s, he⟩ ha
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_eq_single (H.cell (j + 1) (x r)), ite_eq_left (H.mem _ _)]
      · intro u hu hn
        obtain ⟨s, _, he⟩ := mem_image.mp hu
        exact ite_eq_right fun e ↦ hn (H.cell_eq ⟨s, he⟩ e).symm
      · exact fun hn ↦ (hn (mem_image_of_mem _ (mem_univ _))).elim

end Hierarchy
end OnlineMetricMatching.Tree
