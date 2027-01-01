module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeOffer

/-!
# Comparison of the two allocation rewards in one cell

`Contest.change` uses the old optimum against the restriction of any new
feasible solution. In particular it applies to a maximizing new solution.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace OnlineMetricMatching.PathAllocation.RowCharge

/-- A new row's offers in one cell. Weight zero can pad an unused index. -/
structure Offers (N : Type*) where
  weight : N → ℝ
  prob : N → ℝ
  budget : N → ℝ

/-- The two allocation problems share the earlier offers. The old and new
prices and route sets are the same. Only terminal room and the set of offers
change. All sums are over paid edges, padding by zero coefficients as needed. -/
structure Contest (O N T D I : Type*) [Fintype O] [Fintype N] [Fintype T]
    [Fintype D] [Fintype I] (δ C r : ℝ) (a : Offers N) where
  edge : O ⊕ N → T → Prop
  allowed : O ⊕ N → T → D → Prop
  routes : O ⊕ N → Edges T D I
  oldWeight : O → ℝ
  supply : O ⊕ N → ℝ
  cap : ∀ i, supply (.inr i) ≤ 2 * a.weight i * a.prob i
  room : T → ℝ
  left : T → ℝ
  more : ∀ t, left t ≤ room t
  before : O → T → D → ℝ
  after : O ⊕ N → T → D → ℝ
  feasible : Routed edge supply left allowed after
  oldFeasible : Routed (fun i : O ↦ edge (.inl i)) (fun i ↦ supply (.inl i)) room
    (fun i ↦ allowed (.inl i)) before
  optimum : ∀ z, Routed (fun i : O ↦ edge (.inl i)) (fun i ↦ supply (.inl i)) room
    (fun i ↦ allowed (.inl i)) z →
    ∑ i, pay (routes (.inl i)) δ (oldWeight i) (z i) ≤
      ∑ i, pay (routes (.inl i)) δ (oldWeight i) (before i)
  code : ∀ i, 0 < a.weight i → ∃ b,
    Code (routes (.inr i)) (after (.inr i)) b C r (a.budget i)

variable {O N T D I : Type*} [Fintype O] [Fintype N] [Fintype T] [Fintype D] [Fintype I]
    {δ C r : ℝ} {a : Offers N}

/-- Single-cell envelope without the common factor. -/
def Offers.bill (a : Offers N) (r : ℝ) :=
  ∑ i, a.weight i * (a.prob i * a.budget i + r * negMulLog (a.prob i))

namespace Contest

variable (z : Contest O N T D I δ C r a)

/-- All old rewards at the old maximizer. -/
def oldValue := ∑ i, pay (z.routes (.inl i)) δ (z.oldWeight i) (z.before i)

/-- All rewards at the chosen feasible allocation after insertion. -/
def newValue := ∑ i, pay (z.routes i) δ (Sum.elim z.oldWeight a.weight i) (z.after i)

private theorem one (hd : 0 < δ) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (i : N) (hw : 0 ≤ a.weight i) (hp : a.prob i ∈ Set.Icc (0 : ℝ) 1)
    (hb : r ≤ a.budget i) :
    pay (z.routes (.inr i)) δ (a.weight i) (z.after (.inr i)) ≤
      factor δ C * (a.weight i * (a.prob i * a.budget i + r * negMulLog (a.prob i))) := by
  have hcap := (z.feasible.feasible.offer (.inr i)).trans (z.cap i)
  rcases hw.eq_or_lt with h|h
  · have hz : ∀ t d, z.after (.inr i) t d = 0 := by
      intro t d
      have ht := single_le_sum (fun j _ ↦ z.feasible.feasible.nonneg (.inr i) j) (mem_univ t)
      have hd' := single_le_sum (fun j _ ↦ z.feasible.nonneg (.inr i) t j) (mem_univ d)
      rw [← h, mul_zero, zero_mul] at hcap
      exact le_antisymm (hd'.trans (ht.trans hcap)) (z.feasible.nonneg _ _ _)
    simp [pay, routeFlow, hz, offerReward, flowEntropy, ← h]
  obtain ⟨_,hcode⟩ := z.code i h
  exact offer_bound hd hc hr hb h hp (z.feasible.nonneg _) hcap hcode

/-- The allocated part of the potential has coefficient at most eight. -/
theorem change (hd : 0 < δ) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hw : ∀ i, 0 ≤ a.weight i) (hp : ∀ i, a.prob i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, r ≤ a.budget i) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 8) :
    m * (z.newValue - z.oldValue) ≤ 8 * factor δ C * a.bill r := by
  have hold := z.optimum _ (delete_row z.feasible z.more)
  have hnew := sum_le_sum (s := univ) fun i _ ↦ z.one hd hc hr i (hw i) (hp i) (hb i)
  rw [← mul_sum] at hnew
  have h : z.newValue - z.oldValue ≤ factor δ C * a.bill r := by
    unfold newValue oldValue Offers.bill
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith only [hold, hnew]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h hm.1).trans
    (mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (by unfold factor; positivity) ?_))
  exact sum_nonneg fun i _ ↦ mul_nonneg (hw i) (add_nonneg
    (mul_nonneg (hp i).1 (hr.trans (hb i))) (mul_nonneg hr
      (negMulLog_nonneg (hp i).1 (hp i).2)))

end Contest
end OnlineMetricMatching.PathAllocation.RowCharge
