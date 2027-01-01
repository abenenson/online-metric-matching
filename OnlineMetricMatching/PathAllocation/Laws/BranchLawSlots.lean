module

public import OnlineMetricMatching.PathAllocation.Laws.LocalLaw
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Splitting integer capacities into slots

`full_assignment` represents a full transportation matrix by feasible integral
assignments. Zero-capacity columns are allowed. Only positive weights are kept,
so a forbidden entry is avoided by every assignment in the resulting law.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

namespace Law
variable {I : Type} [Fintype I] (P : Law I)

/-- Restrict summation to the positive atoms. -/
theorem sum_positive (f : I → ℝ) :
    (∑ i : {i // 0 < P.p i}, P.p i.val * f i.val) = P.avg f := by
  have he : (∑ i : {i // ¬0 < P.p i}, P.p i.val * f i.val) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [le_antisymm (not_lt.mp i.property) (P.nn _), zero_mul]
  simpa only [he, add_zero, avg] using
    Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < P.p i) (fun i ↦ P.p i * f i)

/-- Remove atoms of probability zero. -/
def positive : Law {i // 0 < P.p i} where
  p i := P.p i.val
  nn i := P.nn i.val
  total := by simpa using (P.sum_positive (fun _ ↦ 1)).trans (P.const 1)

end Law

variable {U X : Type} [Fintype U] [Fintype X]

private theorem perm_law (M : U → U → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1) :
    ∃ P : Law (Equiv.Perm U), ∀ i j, P.avg (fun σ ↦ mark (σ i = j)) = M i j := by
  have h : Matrix.of M ∈ doublyStochastic ℝ U :=
    mem_doublyStochastic_iff_sum.mpr ⟨hn, hr, hc⟩
  obtain ⟨w,hw,ht,hm⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  refine ⟨⟨w,hw,ht⟩, ?_⟩
  intro i j
  have hij := congrArg (fun A : Matrix U U ℝ ↦ A i j) hm
  simp only [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul,
    Matrix.of_apply] at hij
  simpa [Law.avg, mark, eq_comm] using hij

private theorem slot_sum (cap : X → ℕ) (e : U ≃ (Σ x, Fin (cap x))) (f : X → ℝ) :
    ∑ j, f (e j).1 = ∑ x, (cap x : ℝ) * f x := by
  rw [e.sum_comp (fun j ↦ f j.1)]
  simp [Fintype.sum_sigma]

/-- Split each column equally over its slots and apply Birkhoff's theorem.
The row and column totals imply the required equality of cardinalities. -/
theorem full_assignment (cap : X → ℕ) (M : U → X → ℝ) (hn : ∀ r x, 0 ≤ M r x)
    (hr : ∀ r, ∑ x, M r x = 1) (hc : ∀ x, ∑ r, M r x = (cap x : ℝ)) :
    ∃ L : LocalLaw cap U, L.marginal = M ∧
      (∀ i x, occ (L.A i) x = (cap x : ℝ)) ∧ (∀ i r, 0 < M r (L.A i r)) := by
  have card : Fintype.card U = Fintype.card (Σ x, Fin (cap x)) := by
    have h : ∑ r, ∑ x, M r x = ∑ x, ∑ r, M r x := sum_comm
    simp only [hr, hc, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast h
  let e := Fintype.equivOfCardEq card
  let share (r : U) (x : X) := M r x / (cap x : ℝ)
  have recover (r : U) (x : X) : (cap x : ℝ) * share r x = M r x := by
    by_cases h : cap x = 0
    · have h₀ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ ↦ hn j x)).mp
        ((hc x).trans (by simp [h])) r (mem_univ _)
      simp [h,h₀]
    exact mul_div_cancel₀ _ (by exact_mod_cast h)
  have row (r : U) : ∑ j, share r (e j).1 = 1 := by
    rw [slot_sum cap e (share r)]
    simp only [recover, hr]
  have col (j : U) : ∑ r, share r (e j).1 = 1 := by
    have hpos : 0 < cap (e j).1 := Fin.pos (e j).2
    unfold share
    rw [← sum_div, hc, div_self (by positivity)]
  obtain ⟨P,hP⟩ := perm_law (fun r j ↦ share r (e j).1)
    (fun r j ↦ div_nonneg (hn _ _) (by positivity)) row col
  let A (σ : Equiv.Perm U) (r : U) := (e (σ r)).1
  have fill (σ : Equiv.Perm U) (x : X) : occ (A σ) x = (cap x : ℝ) := by
    unfold occ A
    rw [Equiv.sum_comp σ (fun j ↦ mark ((e j).1 = x)), slot_sum cap e (fun z ↦ mark (z = x))]
    simp only [mark, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have marginal (r : U) (x : X) : P.avg (fun σ ↦ mark (A σ r = x)) = M r x := by
    have h (σ : Equiv.Perm U) :
        mark (A σ r = x) = ∑ j, mark (σ r = j) * mark ((e j).1 = x) := by
      simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, A]
    simp only [h, Law.commute, Law.scale_right, hP]
    rw [slot_sum cap e (fun z ↦ share r z * mark (z = x))]
    simp only [recover, mark, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true]
  let L : LocalLaw cap U := ⟨_, P.positive, fun i ↦ A i.val, fun i x ↦ (fill i.val x).le⟩
  refine ⟨L, ?_, fun i x ↦ fill i.val x, ?_⟩
  · funext r x
    exact (P.sum_positive (fun σ ↦ mark (A σ r = x))).trans (marginal r x)
  intro i r
  change 0 < M r (A i.val r)
  rw [← marginal]
  apply lt_of_lt_of_le _ (single_le_sum
    (fun σ _ ↦ mul_nonneg (P.nn σ) (mark_nn (A σ r = A i.val r))) (mem_univ i.val))
  simpa using i.property

end OnlineMetricMatching.PathAllocation
