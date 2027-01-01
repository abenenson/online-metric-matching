module

public import OnlineMetricMatching.PathAllocation.Laws.BranchLawSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing a branch with two groups of dummy rows

The total deficit inside the cell is the branch index. The total deficit
outside is integral by subtraction. Each group independently fills its
deficit, so a permutation respecting the support uses the right number of
slots inside the cell.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Fintype R]

/-- Fill a deficit of n units using n identical rows. This also works when
n is zero, since a nonnegative deficit of total zero vanishes pointwise. -/
private theorem dummy_rows (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) (n : ℕ)
    (ht : ∑ x, f x = (n : ℝ)) :
    ∃ D : Fin n → X → ℝ, (∀ i x, 0 ≤ D i x) ∧ (∀ i, ∑ x, D i x = 1) ∧
      (∀ x, ∑ i, D i x = f x) ∧ ∀ i x, 0 < D i x → 0 < f x := by
  refine ⟨fun _ x ↦ f x / n, fun i x ↦ div_nonneg (hn _) (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro i
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [ht, mul_inv_cancel₀]
    exact_mod_cast (Fin.pos i).ne'
  · intro x
    by_cases h : n = 0
    · have h₀ := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ ↦ hn j)).mp
        (ht.trans (by simp [h])) x (mem_univ _)
      simp [h₀]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by exact_mod_cast h)
  · intro i x h
    exact (hn x).lt_of_ne' fun he ↦ by simp [he] at h

private theorem complete_rows (cap : X → ℕ) (v : X → Prop) (M : R → X → ℝ)
    (hn : ∀ r x, 0 ≤ M r x) (hr : ∀ r, ∑ x, M r x = 1)
    (hc : ∀ x, ∑ r, M r x ≤ (cap x : ℝ)) (n : ℕ)
    (ht : ∑ x, ((cap x : ℝ) - ∑ r, M r x) * mark (v x) = n) :
    ∃ m : ℕ, ∃ B : (R ⊕ Fin n ⊕ Fin m) → X → ℝ,
      (∀ i x, 0 ≤ B i x) ∧ (∀ i, ∑ x, B i x = 1) ∧
      (∀ x, ∑ i, B i x = (cap x : ℝ)) ∧
      (∀ r, B (.inl r) = M r) ∧
      (∀ i x, 0 < B (.inr (.inl i)) x → v x) ∧
      (∀ i x, 0 < B (.inr (.inr i)) x → ¬v x) := by
  let d (x : X) := (cap x : ℝ) - ∑ r, M r x
  let a (x : X) := d x * mark (v x)
  let b (x : X) := d x * mark (¬v x)
  have ha (x) : 0 ≤ a x := mul_nonneg (sub_nonneg.mpr (hc x)) (mark_nn _)
  have hb (x) : 0 ≤ b x := mul_nonneg (sub_nonneg.mpr (hc x)) (mark_nn _)
  have hab (x) : a x + b x = d x := by
    by_cases h : v x <;> simp [a,b,h]
  have hd : ∑ x, d x = (↑(∑ x, cap x) : ℝ) - Fintype.card R := by
    unfold d
    rw [sum_sub_distrib, sum_comm (f := fun x r ↦ M r x)]
    simp [hr]
  have ht' : ∑ x, b x = (↑(∑ x, cap x) : ℝ) - (Fintype.card R + (n : ℝ)) := by
    have h : ∑ x, a x + ∑ x, b x = ∑ x, d x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ hab x
    change ∑ x, a x = (n : ℝ) at ht
    linarith only [h,ht,hd]
  let m := (∑ x, cap x) - (Fintype.card R + n)
  have he : ∑ x, b x = (m : ℝ) := by
    have hle := sub_nonneg.mp ((sum_nonneg (s := univ) (fun x _ ↦ hb x)).trans_eq ht')
    unfold m
    rw [Nat.cast_sub (by exact_mod_cast hle), Nat.cast_add]
    exact ht'
  obtain ⟨A,An,Ar,Ac,As⟩ := dummy_rows a ha n ht
  obtain ⟨B,Bn,Br,Bc,Bs⟩ := dummy_rows b hb m he
  refine ⟨m, Sum.elim M (Sum.elim A B), ?_, ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · rintro (r | i | j)
    · exact hn r
    · exact An i
    · exact Bn j
  · rintro (r | i | j)
    · exact hr r
    · exact Ar i
    · exact Br j
  · intro x
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Ac, Bc, hab, d]
    ring
  · intro i x h
    by_contra he'
    simpa [a,he'] using As i x h
  · intro i x h he'
    simpa [b,he'] using Bs i x h

/-- A unit-row matrix with a prescribed integral cell deficit is a mixture
of feasible assignments having exactly that deficit. -/
theorem assignment_with_count (cap : X → ℕ) (v : X → Prop) (M : R → X → ℝ)
    (hn : ∀ r x, 0 ≤ M r x) (hr : ∀ r, ∑ x, M r x = 1)
    (hc : ∀ x, ∑ r, M r x ≤ (cap x : ℝ)) (n : Fin (cellCap cap v + 1))
    (ht : ∑ x, ((cap x : ℝ) - ∑ r, M r x) * mark (v x) = n.val) :
    ∃ L : LocalLaw cap R, L.marginal = M ∧ ∀ i, L.count v i = n := by
  obtain ⟨m,B,hn',hr',hc',orig,inside,outside⟩ := complete_rows cap v M hn hr hc n.val ht
  obtain ⟨L,hm,hfull,hpos⟩ := full_assignment cap B hn' hr' hc'
  let A (i : L.I) (r : R) := L.A i (.inl r)
  have hfeas (i : L.I) (x : X) : occ (A i) x ≤ (cap x : ℝ) := by
    rw [← hfull i x]
    unfold occ
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ mark_nn _)
  let K : LocalLaw cap R := ⟨L.I, L.P, A, hfeas⟩
  refine ⟨K, ?_, ?_⟩
  · funext r x
    change L.marginal (.inl r) x = M r x
    rw [hm, orig]
  intro i
  change L.I at i
  have hi (j : Fin n.val) : mark (v (L.A i (.inr (.inl j)))) = 1 :=
    mark_true (inside j _ (hpos i _))
  have ho (j : Fin m) : mark (v (L.A i (.inr (.inr j)))) = 0 :=
    mark_false (outside j _ (hpos i _))
  have h : remaining v (fun x ↦ cap x) (L.A i) = 0 := by
    simp [remaining, hfull]
  rw [remaining_eq] at h
  simp only [Fintype.sum_sum_type, hi, ho, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero] at h
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  apply (K.count_cast v i).trans
  rw [remaining_eq]
  change (cellCap cap v : ℝ) - (∑ r : R, mark (v (L.A i (.inl r)))) = _
  linarith only [h]

end OnlineMetricMatching.PathAllocation
