module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.MatrixRepairBranch
import Mathlib.Tactic.Linarith

/-!
# Repair with the count law held fixed

`BranchLaw.repair` realizes all repaired branches in one local assignment law.
`repairDiscrepancy` compares the original and realized marginals with the
same reference rows, summed over any finite collection of cells.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Fintype R]

/-- A remaining count is possible if the inside usage fits the prefix
and the other rows fit outside. The index itself bounds the remaining count. -/
def PossibleCount (cap : X → ℕ) (v : X → Prop) (t : ℕ) (b : Fin (cellCap cap v + 1)) :=
  cellCap cap v - b.val ≤ t ∧ t - (cellCap cap v - b.val) ≤ cellCap cap (fun x ↦ ¬v x)

/-- Simplex indices for a count distribution at prefix length t. -/
abbrev CountIndex (cap : X → ℕ) (v : X → Prop) (t : ℕ) :=
  {b : Fin (cellCap cap v + 1) // PossibleCount cap v t b}

variable {cap : X → ℕ} {v : X → Prop} {t : ℕ}

/-- Restrict a sum with zero entries at impossible counts. -/
theorem sum_possible (f : Fin (cellCap cap v + 1) → ℝ)
    (hz : ∀ b, ¬PossibleCount cap v t b → f b = 0) :
    ∑ b, f b = ∑ b : CountIndex cap v t, f b.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (PossibleCount cap v t) f,
    sum_eq_zero (s := univ) (f := fun b : {b // ¬PossibleCount cap v t b} ↦ f b.val)
      (fun b _ ↦ hz _ b.property), add_zero]

/-- Extend by zero to the count type used by local laws. -/
def extendCounts (p : Law (CountIndex cap v t)) : Law (Fin (cellCap cap v + 1)) where
  p b := if h : PossibleCount cap v t b then p.p ⟨b,h⟩ else 0
  nn b := by split; exact p.nn _; exact le_rfl
  total := by
    rw [sum_possible (t := t) _ (fun _ h ↦ dite_eq_right h)]
    exact (sum_congr rfl fun b _ ↦ dite_eq_left b.property).trans p.total

/-- Violation at one count, using the two complementary group loads. -/
def branchViolation (cap : X → ℕ) (v : X → Prop) (b : Fin (cellCap cap v + 1))
    (w : ℝ) (M : R → X → ℝ) :=
  matrixViolation v w (fun x ↦ cap x * w) ((cellCap cap v - (b.val : ℝ)) * w)
    ((Fintype.card R - (cellCap cap v - (b.val : ℝ))) * w) M

private theorem scaled_side (cap : X → ℕ) (w : ℝ) (v : X → Prop) :
    sideMass v (fun x ↦ cap x * w) = cellCap cap v * w := by
  rw [cellCap_cast, sum_mul]
  exact sum_congr rfl fun x _ ↦ mul_right_comm _ _ _

private theorem repairCount {b : Fin (cellCap cap v + 1)} {w : ℝ} {M : R → X → ℝ}
    (hw : 0 ≤ w) (hs : w ≠ 0 → PossibleCount cap v (Fintype.card R) b)
    (hn : ∀ r x, 0 ≤ M r x) :
    ∃ Y : R → X → ℝ, (∀ r x, 0 ≤ Y r x) ∧ (∀ r, ∑ x, Y r x = w) ∧
      (∀ x, ∑ r, Y r x ≤ cap x * w) ∧ sideMass v (leafMass Y) =
        (cellCap cap v - (b.val : ℝ)) * w ∧
      tableDistance M Y ≤ 3 * branchViolation cap v b w M := by
  let n := cellCap cap v - b.val
  have hb : b.val ≤ cellCap cap v := Nat.le_of_lt_succ b.isLt
  have he : (n : ℝ) = cellCap cap v - (b.val : ℝ) := Nat.cast_sub hb
  have outside : 0 ≤ ((Fintype.card R : ℝ) - ↑n) * w ∧
      ((Fintype.card R : ℝ) - ↑n) * w ≤ cellCap cap (fun x ↦ ¬v x) * w := by
    by_cases hz : w = 0
    · simp [hz]
    obtain ⟨h,k⟩ := hs hz
    rw [← Nat.cast_sub (show n ≤ Fintype.card R from h)]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hw,
      mul_le_mul_of_nonneg_right (by exact_mod_cast k) hw⟩
  rw [he] at outside
  have inside : 0 ≤ (cellCap cap v - (b.val : ℝ)) * w :=
    mul_nonneg (he ▸ Nat.cast_nonneg n) hw
  obtain ⟨Y,hy,hr,hc,hu,_,hd⟩ := repairMatrix (v := v) hn hw
    (fun x ↦ mul_nonneg (Nat.cast_nonneg (cap x)) hw) inside outside.1
    (by
      rw [scaled_side]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hw)
    (by rw [scaled_side]; exact outside.2) (by rw [← add_mul,add_sub_cancel])
  exact ⟨Y,hy,hr,hc,hu,hd⟩

/-- Sum the joint entries over the count label, including for unrepaired tables. -/
def sumBranches {B : Type} [Fintype B] (M : B → R → X → ℝ) (r : R) (x : X) :=
  ∑ b, M b r x

/-- Projection to the row marginals contracts the sum of absolute differences. -/
theorem sumBranches_distance {B : Type} [Fintype B] (M N : B → R → X → ℝ) :
    tableDistance (sumBranches M) (sumBranches N) ≤ ∑ b, tableDistance (M b) (N b) := by
  unfold tableDistance sumBranches
  rw [sum_comm (f := fun b r ↦ ∑ x, |M b r x - N b r x|)]
  apply sum_le_sum
  intro r _
  rw [sum_comm (f := fun b x ↦ |M b r x - N b r x|)]
  apply sum_le_sum
  intro x _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- The change at one site of one row is at most the joint table distance. -/
theorem marginal_change (M N : R → X → ℝ) (r : R) (x : X) :
    |M r x - N r x| ≤ tableDistance M N :=
  (single_le_sum (f := fun y ↦ |M r y - N r y|) (fun _ _ ↦ abs_nonneg _) (mem_univ x)).trans
    (single_le_sum (f := fun j ↦ ∑ y, |M j y - N j y|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ r))

/-- Changing the local rows changes their discrepancy by at most their distance. -/
theorem discrepancy_change (M N μ : R → X → ℝ) :
    |tableDistance M μ - tableDistance N μ| ≤ tableDistance M N := by
  unfold tableDistance
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  simpa only [sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le_abs_sub (M r x - μ r x) (N r x - μ r x)

variable {p : Law (Fin (cellCap cap v + 1))} {M : Fin (cellCap cap v + 1) → R → X → ℝ}

/-- Simultaneously realize the repaired matrices, keeping the given count law.
No consistency between the original row totals and branch weights is needed. -/
theorem BranchLaw.repair (hs : ∀ b, p.p b ≠ 0 → PossibleCount cap v (Fintype.card R) b)
    (hn : ∀ b r x, 0 ≤ M b r x) :
    ∃ L : LocalLaw cap R, L.countLaw v = p ∧ BranchLaw cap v p (L.joint v) ∧
      (∀ b, tableDistance (M b) (L.joint v b) ≤ 3 * branchViolation cap v b (p.p b) (M b)) ∧
      tableDistance (sumBranches M) L.marginal ≤
        3 * ∑ b, branchViolation cap v b (p.p b) (M b) := by
  choose Y hy hr hc hu hd using fun b ↦ repairCount (p.nn b) (hs b) (hn b)
  have h : BranchLaw cap v p Y := ⟨hy,hr,hc,hu⟩
  obtain ⟨L,hp,hL⟩ := h.realize
  have hm : L.marginal = sumBranches Y := by
    funext r x
    rw [← L.sum_joint v, hL]
    rfl
  refine ⟨L,hp,by rwa [hL],by rwa [hL],?_⟩
  rw [hm, mul_sum]
  exact (sumBranches_distance M Y).trans (sum_le_sum fun b _ ↦ hd b)

/-- Repair directly on the simplex of possible counts. The input matrices
can be the slices of the row distributions on count-site pairs. -/
theorem repairSimplex (P : Law (CountIndex cap v (Fintype.card R)))
    (A : CountIndex cap v (Fintype.card R) → R → X → ℝ) (hn : ∀ b r x, 0 ≤ A b r x) :
    ∃ L : LocalLaw cap R, L.countLaw v = extendCounts P ∧
      BranchLaw cap v (extendCounts P) (L.joint v) ∧
      (∀ b, tableDistance (A b) (L.joint v b.val) ≤
        3 * branchViolation cap v b.val (P.p b) (A b)) ∧
      tableDistance (sumBranches A) L.marginal ≤
        3 * ∑ b, branchViolation cap v b.val (P.p b) (A b) := by
  let Z (b : Fin (cellCap cap v + 1)) :=
    if h : PossibleCount cap v (Fintype.card R) b then A ⟨b,h⟩ else 0
  have nz (b r x) : 0 ≤ Z b r x := by
    unfold Z
    split
    · exact hn _ _ _
    exact le_rfl
  have hz (b) (h : ¬PossibleCount cap v (Fintype.card R) b) : (extendCounts P).p b = 0 :=
    dite_eq_right h
  obtain ⟨L,hL,hB,hd,_⟩ := BranchLaw.repair (p := extendCounts P)
    (fun b hb ↦ Classical.byContradiction fun h ↦ hb (hz b h)) nz
  let Y (b : CountIndex cap v (Fintype.card R)) := L.joint v b.val
  have dist (b : CountIndex cap v (Fintype.card R)) :
      tableDistance (A b) (Y b) ≤ 3 * branchViolation cap v b.val (P.p b) (A b) := by
    simpa only [Z,extendCounts,dite_eq_left b.property,Y] using hd b.val
  have hm : L.marginal = sumBranches Y := by
    funext r x
    rw [← L.sum_joint v]
    exact sum_possible _ (fun b h ↦ hB.zero (hz b h) r x)
  refine ⟨L,hL,hB,dist,?_⟩
  rw [hm,mul_sum]
  exact (sumBranches_distance A Y).trans (sum_le_sum fun b _ ↦ dist b)

/-- For a family of cells, preserve each count law, bound each marginal change,
and control the change of total discrepancy against the common rows. -/
theorem repairDiscrepancy {V : Type} (S : Finset V) (cell : V → X → Prop) (μ : R → X → ℝ)
    (P : ∀ w, Law (CountIndex cap (cell w) (Fintype.card R)))
    (A : ∀ w, CountIndex cap (cell w) (Fintype.card R) → R → X → ℝ)
    (hn : ∀ w b r x, 0 ≤ A w b r x) :
    ∃ L : V → LocalLaw cap R,
      (∀ w, (L w).countLaw (cell w) = extendCounts (P w)) ∧
      (∀ w, BranchLaw cap (cell w) (extendCounts (P w)) ((L w).joint (cell w))) ∧
      (∀ w, tableDistance (sumBranches (A w)) (L w).marginal ≤
        3 * ∑ b, branchViolation cap (cell w) b.val ((P w).p b) (A w b)) ∧
      (∀ w r x, |sumBranches (A w) r x - (L w).marginal r x| ≤
        3 * ∑ b, branchViolation cap (cell w) b.val ((P w).p b) (A w b)) ∧
      |(∑ w ∈ S, tableDistance (sumBranches (A w)) μ) -
        ∑ w ∈ S, tableDistance (L w).marginal μ| ≤
        3 * ∑ w ∈ S, ∑ b, branchViolation cap (cell w) b.val ((P w).p b) (A w b) := by
  choose L hp hB _ hd using fun w ↦ repairSimplex (P w) (A w) (hn w)
  refine ⟨L,hp,hB,hd,fun w r x ↦ (marginal_change _ _ r x).trans (hd w),?_⟩
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun w _ ↦ (discrepancy_change _ _ μ).trans (hd w))

end OnlineMetricMatching.PathAllocation
