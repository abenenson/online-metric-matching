module

public import OnlineMetricMatching.PathAllocation.Coverage.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One local assignment law

Each cell can use its own finite sample space. Deleting a row preserves that
space, so both counts and the deleted destination have a canonical coupling.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {I J X R : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype R]

theorem mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> simp

namespace Law

/-- Distribution of a finite observation. -/
def image (P : Law I) (g : I → J) : Law J where
  p j := P.avg fun i ↦ mark (g i = j)
  nn j := sum_nonneg fun i _ ↦ mul_nonneg (P.nn i) (mark_nn _)
  total := by
    rw [← P.commute]
    simp [mark, P.const]

theorem avg_image (P : Law I) (g : I → J) (f : J → ℝ) :
    (P.image g).avg f = P.avg (fun i ↦ f (g i)) := by
  simp only [image, avg, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, mark, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

theorem scale_right (P : Law I) (a : ℝ) (f : I → ℝ) :
    P.avg (fun i ↦ f i * a) = P.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem ext_p {P Q : Law I} (h : ∀ i, P.p i = Q.p i) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

theorem image_comp {K : Type} [Fintype K] (P : Law I) (g : I → J) (h : J → K) :
    (P.image g).image h = P.image (fun i ↦ h (g i)) := by
  apply ext_p
  intro j
  exact P.avg_image g (fun b ↦ mark (h b = j))

theorem sub_avg (P : Law I) (f g : I → ℝ) :
    P.avg (fun i ↦ f i - g i) = P.avg f - P.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

/-- Threshold k denotes the event of at least k+1 remaining units. -/
def tail {n : ℕ} (P : Law (Fin (n+1))) (k : ℕ) :=
  P.avg fun b ↦ mark (k < b.val)

private theorem layers {n : ℕ} (b : Fin (n+1)) :
    (∑ k ∈ range n, mark (k < b.val)) = (b.val : ℝ) := by
  have he : (range n).filter (· < b.val) = range b.val := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  have hm (k : ℕ) : mark (k < b.val) = if k < b.val then 1 else 0 := by
    split <;> simp_all
  simp only [hm, sum_boole, he, card_range]

theorem mean_tail {n : ℕ} (P : Law (Fin (n+1))) :
    P.avg (fun b ↦ (b.val : ℝ)) = ∑ k ∈ range n, P.tail k := by
  simp only [tail, ← layers, avg, mul_sum]
  rw [sum_comm]

private theorem layers_gap {n : ℕ} (a b : Fin (n+1)) :
    max ((b.val : ℝ) - a.val) 0 =
      ∑ k ∈ range n, (1 - mark (k < a.val)) * mark (k < b.val) := by
  rcases le_total a.val b.val with h | h
  · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← layers b, ← layers a,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold mark
    split_ifs <;> first | norm_num1; done | omega
  rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  symm
  apply sum_eq_zero
  intro k _
  unfold mark
  split_ifs <;> first | norm_num1; done | omega

/-- Half the mean absolute difference of independent counts. -/
theorem variation_tail {n : ℕ} (P : Law (Fin (n+1))) :
    P.variation (fun b ↦ (b.val : ℝ)) =
      ∑ k ∈ range n, P.tail k * (1 - P.tail k) := by
  rw [← P.positiveGap]
  have sw (f : Fin (n+1) → ℕ → ℝ) :
      P.avg (fun b ↦ ∑ k ∈ range n, f b k) = ∑ k ∈ range n, P.avg (fun b ↦ f b k) := by
    simp only [avg, mul_sum]
    rw [sum_comm]
  simp only [layers_gap, sw, scale]
  apply sum_congr rfl
  intro k _
  unfold tail
  rw [scale_right, sub_avg, const, mul_comm]

end Law

/-- Capacity inside the specified cell. -/
def cellCap (cap : X → ℕ) (v : X → Prop) : ℕ := ∑ x, if v x then cap x else 0

theorem cellCap_cast (cap : X → ℕ) (v : X → Prop) :
    (cellCap cap v : ℝ) = ∑ x, (cap x : ℝ) * mark (v x) := by
  simp [cellCap, mark, mul_ite]

theorem remaining_eq (cap : X → ℕ) (v : X → Prop) (A : R → X) :
    remaining v (fun x ↦ cap x) A = (cellCap cap v : ℝ) - ∑ r, mark (v (A r)) := by
  simp only [remaining, occ, sub_mul, sum_sub_distrib, sum_mul, cellCap_cast]
  congr 1
  rw [sum_comm]
  simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- Samples are feasible even when some probabilities vanish. -/
structure LocalLaw (cap : X → ℕ) (R : Type) [Fintype R] where
  I : Type
  [finite : Fintype I]
  P : Law I
  A : I → R → X
  feasible : ∀ i x, occ (A i) x ≤ (cap x : ℝ)

attribute [instance] LocalLaw.finite

namespace LocalLaw

variable {cap : X → ℕ} (L : LocalLaw cap R)

/-- Destination probabilities for a past row. -/
def marginal (r : R) (x : X) := L.P.avg fun i ↦ mark (L.A i r = x)

/-- Remaining integer count, bounded by the entire capacity of the cell. -/
def count (v : X → Prop) (i : L.I) : Fin (cellCap cap v + 1) :=
  ⟨cellCap cap v - #{r | v (L.A i r)}, by omega⟩

theorem count_cast (v : X → Prop) (i : L.I) :
    ((L.count v i).val : ℝ) = remaining v (fun x ↦ cap x) (L.A i) := by
  have hn : 0 ≤ remaining v (fun x ↦ cap x) (L.A i) :=
    sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (L.feasible i x)) (mark_nn _)
  rw [remaining_eq] at hn ⊢
  simp only [mark, sum_boole] at hn ⊢
  exact Nat.cast_sub (Nat.cast_le (α := ℝ) |>.mp (sub_nonneg.mp hn))

/-- The count distribution for this cell. -/
def countLaw (v : X → Prop) := L.P.image (L.count v)

/-- Joint branch and destination probabilities. -/
def joint (v : X → Prop) (b : Fin (cellCap cap v + 1)) (r : R) (x : X) :=
  L.P.avg fun i ↦ mark (L.count v i = b) * mark (L.A i r = x)

theorem sum_joint (v : X → Prop) (r : R) (x : X) :
    ∑ b, L.joint v b r x = L.marginal r x := by
  unfold joint
  rw [← L.P.commute]
  simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, marginal]

theorem event (r : R) (v : X → Prop) :
    L.P.avg (fun i ↦ mark (v (L.A i r))) = ∑ x, L.marginal r x * mark (v x) := by
  simp only [marginal, Law.avg, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, mark, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

theorem mean_room (v : X → Prop) :
    L.P.avg (fun i ↦ remaining v (fun x ↦ cap x) (L.A i)) =
      (cellCap cap v : ℝ) - ∑ r, ∑ x, L.marginal r x * mark (v x) := by
  simp only [remaining_eq, Law.sub_avg, Law.const, Law.commute, event]

theorem mean_tail (v : X → Prop) :
    L.P.avg (fun i ↦ remaining v (fun x ↦ cap x) (L.A i)) =
      ∑ k ∈ range (cellCap cap v), (L.countLaw v).tail k := by
  rw [← Law.mean_tail, countLaw, Law.avg_image]
  simp only [count_cast]

theorem variation_tail (v : X → Prop) :
    L.P.variation (fun i ↦ remaining v (fun x ↦ cap x) (L.A i)) =
      ∑ k ∈ range (cellCap cap v), (L.countLaw v).tail k * (1 - (L.countLaw v).tail k) := by
  rw [← Law.variation_tail]
  simp only [Law.variation, countLaw, Law.avg_image, count_cast]

/-- Remove one row on the original sample space. -/
def delete (r : R) : LocalLaw cap {j : R // j ≠ r} where
  I := L.I
  P := L.P
  A i j := L.A i j.val
  feasible i x := by
    have h := L.feasible i x
    unfold occ at h ⊢
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r] at h
    exact (le_add_of_nonneg_left (mark_nn _)).trans h

omit [Fintype X] in
theorem delete_marginal (r : R) (j : {j : R // j ≠ r}) (x : X) :
    (L.delete r).marginal j x = L.marginal j.val x := rfl

theorem delete_count (v : X → Prop) (r : R) (i : L.I) :
    ((L.delete r).count v i).val =
      (L.count v i).val + if v (L.A i r) then 1 else 0 := by
  have he : (((L.delete r).count v i).val : ℝ) =
      ((L.count v i).val : ℝ) + mark (v (L.A i r)) := by
    apply ((L.delete r).count_cast v i).trans
    rw [L.count_cast, remaining_eq, remaining_eq,
      Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ mark (v (L.A i j))) r]
    change (cellCap cap v : ℝ) - (∑ j : {j // j ≠ r}, mark (v (L.A i j.val))) = _
    ring
  unfold mark at he
  split_ifs at he ⊢ <;> exact_mod_cast he

/-- The old count is the count after deletion. The new count refers to the
full prefix. All three projections of the coupling are specified. -/
theorem delete_coupling (v : X → Prop) (r : R) :
    ∃ C : Law (Fin (cellCap cap v + 1) × Fin (cellCap cap v + 1) × X),
      C.image Prod.fst = (L.delete r).countLaw v ∧
      C.image (fun a ↦ a.2.1) = L.countLaw v ∧
      (∀ x, (C.image (fun a ↦ a.2.2)).p x = L.marginal r x) ∧
      (∀ b x, C.avg (fun a ↦ mark (a.2.1 = b) * mark (a.2.2 = x)) = L.joint v b r x) ∧
      ∀ a, C.p a ≠ 0 → a.1.val = a.2.1.val + if v a.2.2 then 1 else 0 := by
  let g (i : L.I) := ((L.delete r).count v i, L.count v i, L.A i r)
  refine ⟨L.P.image g, L.P.image_comp g _, L.P.image_comp g _, ?_, ?_, ?_⟩
  · intro x
    rw [Law.image_comp]
    rfl
  · intro b x
    rw [Law.avg_image]
    rfl
  intro a ha
  by_contra h
  apply ha
  change ∑ i, L.P.p i * mark (g i = a) = 0
  apply sum_eq_zero
  intro i _
  have hn : g i ≠ a := by
    rintro rfl
    exact h (L.delete_count v r i)
  rw [mark_false hn, mul_zero]

/-- The local law supplies the two samples to the path argument. Both the
available offer mass and the terminal room depend only on the row marginals. -/
theorem coverage {O W : Type} [Fintype O] [Fintype W] (F : Offers X R O W)
    (v : X → Prop) (tag : X → W → Prop) (x : R → X)
    (pay : ∀ i j, F.Pays v tag x (L.A i) (L.A j)) :
    ∃ y, CoverageFeasible F.ok
      (fun o ↦ 2 * F.weight o * ∑ z, L.marginal (F.row o) z * mark (F.event o z))
      (fun w ↦ (cellCap cap (fun z ↦ tag z w) : ℝ) -
        ∑ r, ∑ z, L.marginal r z * mark (tag z w)) y ∧
      ∑ k ∈ range (cellCap cap v), (L.countLaw v).tail k * (1 - (L.countLaw v).tail k)
        ≤ ∑ o, ∑ w, y o w := by
  have hr (w : W) : L.P.avg (fun i ↦ room tag (fun z ↦ cap z) (L.A i) w) =
      (cellCap cap (fun z ↦ tag z w) : ℝ) - ∑ r, ∑ z, L.marginal r z * mark (tag z w) :=
    L.mean_room (fun z ↦ tag z w)
  simpa only [hr, L.event, L.variation_tail] using
    F.coverage v tag x (fun z ↦ cap z) L.P L.A L.feasible pay

end LocalLaw
end OnlineMetricMatching.PathAllocation
