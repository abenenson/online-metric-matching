module

public import OnlineMetricMatching.PathAllocation.Laws.BranchLawFill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear description of a local assignment law

The variables are count probabilities and one row-by-site matrix per count.
`BranchLaw.realize` produces a law with exactly these joint probabilities.
`LocalLaw.branches` proves the converse. Only the proof uses permutations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Fintype R]

/-- The last equality prescribes the used count within the cell. Each matrix
is unnormalized, with the mass of its branch in every row. -/
structure BranchLaw (cap : X → ℕ) (v : X → Prop)
    (p : Law (Fin (cellCap cap v + 1))) (M : Fin (cellCap cap v + 1) → R → X → ℝ) : Prop where
  nonneg : ∀ b r x, 0 ≤ M b r x
  row : ∀ b r, ∑ x, M b r x = p.p b
  col : ∀ b x, ∑ r, M b r x ≤ (cap x : ℝ) * p.p b
  used : ∀ b, ∑ x, (∑ r, M b r x) * mark (v x) =
    ((cellCap cap v : ℝ) - b.val) * p.p b

variable {cap : X → ℕ} {v : X → Prop} {p : Law (Fin (cellCap cap v + 1))}
  {M : Fin (cellCap cap v + 1) → R → X → ℝ}

namespace BranchLaw

theorem zero (h : BranchLaw cap v p M) {b} (hb : p.p b = 0) (r : R) (x : X) :
    M b r x = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun z _ ↦ h.nonneg b r z)).mp
    ((h.row b r).trans hb) x (mem_univ x)

/-- Normalize only a positive branch. The result has constant count on
its entire sample space. -/
theorem conditional (h : BranchLaw cap v p M) (b) (hb : 0 < p.p b) :
    ∃ L : LocalLaw cap R, L.marginal = (fun r x ↦ M b r x / p.p b) ∧
      ∀ i, L.count v i = b := by
  apply assignment_with_count
  · exact fun r x ↦ div_nonneg (h.nonneg b r x) hb.le
  · intro r
    simp only [div_eq_mul_inv, ← sum_mul, h.row, mul_inv_cancel₀ hb.ne']
  · intro x
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hb).mpr (h.col b x)
  · have hsum : ∑ x, (∑ r, M b r x / p.p b) * mark (v x) =
        ((cellCap cap v : ℝ) - b.val) := by
      simp only [div_eq_mul_inv, ← sum_mul]
      simp_rw [mul_right_comm _ (p.p b)⁻¹]
      rw [← sum_mul, h.used, mul_inv_cancel_right₀ hb.ne']
    simp only [sub_mul, sum_sub_distrib, ← cellCap_cast, hsum, sub_sub_cancel]

end BranchLaw

namespace Law

/-- A finite mixture, keeping the component label as part of the sample. -/
def mixture {B : Type} [Fintype B] {I : B → Type} [∀ b, Fintype (I b)]
    (P : Law B) (Q : ∀ b, Law (I b)) : Law (Σ b, I b) where
  p i := P.p i.1 * (Q i.1).p i.2
  nn i := mul_nonneg (P.nn _) ((Q _).nn _)
  total := by
    simp only [Fintype.sum_sigma, ← mul_sum]
    apply Eq.trans _ P.total
    exact sum_congr rfl fun b _ ↦ by rw [(Q b).total, mul_one]

theorem avg_mixture {B : Type} [Fintype B] {I : B → Type} [∀ b, Fintype (I b)]
    (P : Law B) (Q : ∀ b, Law (I b)) (f : (Σ b, I b) → ℝ) :
    (P.mixture Q).avg f = P.avg (fun b ↦ (Q b).avg fun j ↦ f ⟨b,j⟩) := by
  simp only [mixture, avg, Fintype.sum_sigma, mul_sum, mul_assoc]

end Law

/-- Every table satisfying the branch constraints has a realization with the
prescribed count distribution and all joint count and row probabilities. -/
theorem BranchLaw.realize (h : BranchLaw cap v p M) :
    ∃ L : LocalLaw cap R, L.countLaw v = p ∧ L.joint v = M := by
  let B := {b // 0 < p.p b}
  choose K hm hc using fun b : B ↦ h.conditional b.val b.property
  let Q (b : B) := (K b).P
  let L : LocalLaw cap R := ⟨Σ b : B, (K b).I, p.positive.mixture Q,
    fun i ↦ (K i.1).A i.2, fun i ↦ (K i.1).feasible i.2⟩
  have he (b : B) (i : (K b).I) : L.count v ⟨b,i⟩ = b.val := hc b i
  have avg (f : L.I → ℝ) :
      L.P.avg f = p.positive.avg (fun b ↦ (K b).P.avg (fun i ↦ f ⟨b,i⟩)) :=
    p.positive.avg_mixture Q f
  refine ⟨L, Law.ext_p ?_, ?_⟩
  · intro b
    change L.P.avg (fun i ↦ mark (L.count v i = b)) = p.p b
    rw [avg]
    simp only [he, Law.const]
    apply (p.sum_positive (fun j ↦ mark (j = b))).trans
    simp only [Law.avg, mark, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  · funext b r x
    unfold LocalLaw.joint
    rw [avg]
    simp only [he, Law.scale]
    have hcond (j : B) :
        (K j).P.avg (fun i ↦ mark (L.A ⟨j,i⟩ r = x)) = M j.val r x / p.p j.val :=
      congrFun (congrFun (hm j) r) x
    simp only [hcond]
    apply (p.sum_positive (fun j ↦ mark (j = b) * (M j r x / p.p j))).trans
    unfold Law.avg
    simp only [mark, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    by_cases hb : p.p b = 0
    · simp [hb, h.zero hb]
    exact mul_div_cancel₀ _ hb

/-- Extract the same linear table from a given assignment law. -/
theorem LocalLaw.branches (L : LocalLaw cap R) (v : X → Prop) :
    BranchLaw cap v (L.countLaw v) (L.joint v) := by
  have hcol (b : Fin (cellCap cap v + 1)) (x : X) :
      ∑ r, L.joint v b r x =
        L.P.avg (fun i ↦ mark (L.count v i = b) * occ (L.A i) x) := by
    simp only [LocalLaw.joint, occ, mul_sum, Law.commute]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b r x
    exact sum_nonneg fun i _ ↦ mul_nonneg (L.P.nn i) (mul_nonneg (mark_nn _) (mark_nn _))
  · intro b r
    unfold LocalLaw.joint
    rw [← L.P.commute]
    simp only [← mul_sum, mark, sum_ite_eq, mem_univ, ite_true, mul_one]
    rfl
  · intro b x
    rw [hcol]
    change _ ≤ (cap x : ℝ) * L.P.avg (fun i ↦ mark (L.count v i = b))
    rw [← Law.scale]
    apply L.P.mono
    intro i
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (L.feasible i x) (mark_nn _)
  · intro b
    have used (i : L.I) :
        ∑ x, occ (L.A i) x * mark (v x) = (cellCap cap v : ℝ) - (L.count v i).val := by
      rw [L.count_cast]
      simp only [remaining, sub_mul, sum_sub_distrib, ← cellCap_cast, sub_sub_cancel]
    simp only [hcol, ← Law.scale_right, ← Law.commute, mul_assoc, ← mul_sum, used]
    change _ = _ * L.P.avg (fun i ↦ mark (L.count v i = b))
    rw [← Law.scale]
    congr 1
    funext i
    by_cases e : L.count v i = b <;> simp [e]

/-- The additional equations linking the common row marginals to the table
are just sums of the branch entries. -/
theorem branchLaw_iff (μ : R → X → ℝ) :
    (BranchLaw cap v p M ∧ (∀ r x, ∑ b, M b r x = μ r x)) ↔
      ∃ L : LocalLaw cap R, L.countLaw v = p ∧ L.joint v = M ∧ L.marginal = μ := by
  constructor
  · rintro ⟨h,hm⟩
    obtain ⟨L,hp,hj⟩ := h.realize
    refine ⟨L,hp,hj,?_⟩
    funext r x
    rw [← L.sum_joint v, hj, hm]
  rintro ⟨L,rfl,rfl,rfl⟩
  exact ⟨L.branches v, L.sum_joint v⟩

/-- Delete a row directly from the finite linear description. The resulting
old-prefix table has all the surviving row marginals. The transition law
retains even the prescribed joint entries of the deleted row and new count. -/
theorem BranchLaw.delete (h : BranchLaw cap v p M) {μ : R → X → ℝ}
    (hm : ∀ r x, ∑ b, M b r x = μ r x) (r : R) :
    ∃ p₀ : Law (Fin (cellCap cap v + 1)),
    ∃ M₀ : Fin (cellCap cap v + 1) → {j // j ≠ r} → X → ℝ,
    ∃ C : Law (Fin (cellCap cap v + 1) × Fin (cellCap cap v + 1) × X),
      BranchLaw cap v p₀ M₀ ∧
      (∀ j x, ∑ b, M₀ b j x = μ j.val x) ∧
      C.image Prod.fst = p₀ ∧ C.image (fun a ↦ a.2.1) = p ∧
      (∀ x, (C.image (fun a ↦ a.2.2)).p x = μ r x) ∧
      (∀ b x, C.avg (fun a ↦ mark (a.2.1 = b) * mark (a.2.2 = x)) = M b r x) ∧
      ∀ a, C.p a ≠ 0 → a.1.val = a.2.1.val + if v a.2.2 then 1 else 0 := by
  obtain ⟨L,hp,hj,hμ⟩ := (branchLaw_iff μ).mp ⟨h,hm⟩
  obtain ⟨C,h₀,h₁,hd,hjoint,hs⟩ := L.delete_coupling v r
  refine ⟨_, _, C, (L.delete r).branches v, ?_, h₀, h₁.trans hp, ?_, ?_, hs⟩
  · intro j x
    rw [LocalLaw.sum_joint, LocalLaw.delete_marginal, hμ]
  · simpa only [hμ] using hd
  · simpa only [hj] using hjoint

/-- Use the linear description for one cell to invoke coverage. No joint
realization across cells is required. -/
theorem BranchLaw.coverage (h : BranchLaw cap v p M) {μ : R → X → ℝ}
    (hm : ∀ r x, ∑ b, M b r x = μ r x)
    {O W : Type} [Fintype O] [Fintype W] (F : Offers X R O W)
    (tag : X → W → Prop) (x : R → X)
    (pay : ∀ A B, (∀ z, occ A z ≤ (cap z : ℝ)) →
      (∀ z, occ B z ≤ (cap z : ℝ)) → F.Pays v tag x A B) :
    ∃ y, CoverageFeasible F.ok
      (fun o ↦ 2 * F.weight o * ∑ z, μ (F.row o) z * mark (F.event o z))
      (fun w ↦ (cellCap cap (fun z ↦ tag z w) : ℝ) -
        ∑ r, ∑ z, μ r z * mark (tag z w)) y ∧
      ∑ k ∈ range (cellCap cap v), p.tail k * (1 - p.tail k) ≤ ∑ o, ∑ w, y o w := by
  obtain ⟨L,hp,_,hμ⟩ := (branchLaw_iff μ).mp ⟨h,hm⟩
  simpa only [hp,hμ] using L.coverage F v tag x
    (fun i j ↦ pay _ _ (L.feasible i) (L.feasible j))

end OnlineMetricMatching.PathAllocation
