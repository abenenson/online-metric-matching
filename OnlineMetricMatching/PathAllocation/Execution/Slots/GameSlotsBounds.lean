module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlots
import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParametersSize

/-!
# Polynomial storage for the sampled game

`bounds` includes every hole in the layouts. The common upper bound is the
same integer `GameExpansion.P` used for the sampled game data.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.GameSlots

open LocalArrays (Slots)
open SampleTree (top)
open Fintype (card)

variable {k t a b i j : ℕ}

private theorem raiseDegree (h : a ≤ (k+1)^i) (hij : i ≤ j) : a ≤ (k+1)^j :=
  h.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hij)

private theorem times (ha : a ≤ (k+1)^i) (hb : b ≤ (k+1)^j) :
    a * b ≤ (k+1)^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem plus (hk : 1 ≤ k) (ha : a ≤ (k+1)^i) (hb : b ≤ (k+1)^j) :
    a + b ≤ (k+1)^(max i j + 1) := by
  rw [pow_succ]
  apply (Nat.add_le_add (raiseDegree ha (le_max_left i j))
    (raiseDegree hb (le_max_right i j))).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)

private theorem mesh (hk : 1 ≤ k) : top k + 2 ≤ (k+1)^6 := by
  have hl : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  have ht := SampleParameters.top_le k
  rw [pow_succ]
  exact (show top k + 2 ≤ 2^5 * (k+1) by omega).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 5))

private theorem small (h : a ≤ (k+1)^i) (hi : i ≤ 100) : a ≤ GameExpansion.P k :=
  raiseDegree h hi

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)

/-- Physical sizes and strides, including the intermediate tables. -/
structure Bounds : Prop where
  unit : singleton.size ≤ GameExpansion.P k
  signs : bit.size ≤ GameExpansion.P k
  bins : (bin k).size ≤ GameExpansion.P k
  offers : (offer t k).size ≤ GameExpansion.P k
  edges : (edge G V).size ≤ GameExpansion.P k
  rows : (blocks G V).size ≤ GameExpansion.P k
  count : ∀ v, (counts G v).size ≤ GameExpansion.P k
  columns : ∀ b, (fiber G e V b).size ≤ GameExpansion.P k
  stride : entryWidth G V ≤ GameExpansion.P k
  product : (entries G e V).size ≤ GameExpansion.P k
  tail : (tree G e V).size ≤ GameExpansion.P k
  tests : (GameSlots.tests t e).size ≤ GameExpansion.P k
  testStride : matrixWidth G ≤ GameExpansion.P k
  penalties : (matrix G e V).size ≤ GameExpansion.P k
  routeRow : (flowRow G e V).size ≤ GameExpansion.P k
  routes : (flow G e V).size ≤ GameExpansion.P k
  expansion : (atoms G e V).size ≤ GameExpansion.P k

/-- No lower threshold on the number of copies beyond positivity is needed. -/
theorem bounds (hk : 1 ≤ k) (hx : card X ≤ k) (hv : V.size ≤ (k+1)^5)
    (ht : t+1 ≤ ∑ x, G.cap x) (hc : ∑ x, G.cap x ≤ G.m) (hm : G.m ≤ k^10) :
    Bounds G e V := by
  have one : 1 ≤ (k+1)^0 := by simp
  have two : 2 ≤ (k+1)^1 := by simpa using Nat.succ_le_succ hk
  have x : card X ≤ (k+1)^1 := by simpa using hx.trans (Nat.le_succ k)
  have m := hm.trans (Nat.pow_le_pow_left (Nat.le_succ k) 10)
  have r := ht.trans (hc.trans m)
  have s := mesh hk
  have binSize := (Nat.le_succ (top k + 1)).trans s
  have level := (Nat.succ_le_succ (SampleParameters.topLevel_le hk)).trans binSize
  have o : (offer t k).size ≤ _ :=
    times r (plus hk one (times binSize (times level s)))
  have rows : (blocks G V).size ≤ _ :=
    plus hk hv (plus hk r (plus hk hv (plus hk (times hv r) (times hv o))))
  have c := plus hk m one
  have v := plus hk hv one
  have stride : entryWidth G V ≤ (k+1)^15 := by
    unfold entryWidth
    rw [limit_eq G hc, sq]
    have h := plus hk (plus hk (times c (plus hk x one)) (times v v)) two
    exact h
  have treeSize : (tree G e V).size ≤ _ :=
    plus hk (times hv (plus hk m m)) (plus hk x (plus hk (times r x) one))
  have testSize : (tests t e).size ≤ _ := plus hk r (plus hk x two)
  have width : matrixWidth G ≤ (k+1)^23 := by
    unfold matrixWidth
    rw [limit_eq G hc]
    have h := times c (plus hk (plus hk r x) two)
    exact h
  have matrixSize : (matrix G e V).size ≤ _ :=
    plus hk (times hv (times r x)) (times hv width)
  have flowRowSize : (flowRow G e V).size ≤ _ :=
    plus hk (times o (plus hk hv x)) (plus hk o hv)
  have flowSize : (flow G e V).size ≤ _ := times hv flowRowSize
  have total : (atoms G e V).size ≤ _ := plus hk treeSize (plus hk matrixSize flowSize)
  exact ⟨small one (by decide), small two (by decide), small binSize (by decide),
    small o (by decide), small hv (by decide),
    small rows (by decide), fun w ↦ (counts_le G hc w).trans (small c (by decide)),
    fun b ↦ (fiber_le G e V b).trans (small stride (by decide)), small stride (by decide),
    small (times rows stride) (by decide), small treeSize (by decide), small testSize (by decide),
    small width (by decide), small matrixSize (by decide), small flowRowSize (by decide),
    small flowSize (by decide), small total (by decide)⟩

end OnlineMetricMatching.PathAllocation.GameSlots
