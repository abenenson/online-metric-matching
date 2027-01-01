module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.CountCoordinatesBlocks

/-!
# Encoding separate assignment laws by simplex coordinates

`SeparateLaws.encode_exact` includes every feasible choice in the product
with zero matrix penalty. For arbitrary product points
`CountCoordinates.repair` gives the reverse comparison with bounded loss.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R V : Type} [Fintype X] [Fintype R] {cap : X → ℕ} {v : X → Prop}

/-- On a feasible branch the outside equality follows by subtracting the
inside count from the sum of all rows. This works at zero weight as well. -/
theorem BranchLaw.violation_zero {p : Law (Fin (cellCap cap v + 1))}
    {M : Fin (cellCap cap v + 1) → R → X → ℝ} (h : BranchLaw cap v p M) (b) :
    branchViolation cap v b (p.p b) (M b) = 0 := by
  have ht : sideMass v (leafMass (M b)) + sideMass (fun x ↦ ¬v x) (leafMass (M b)) =
      Fintype.card R * p.p b := by
    calc
      _ = ∑ x, leafMass (M b) x := by
        unfold sideMass
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ by by_cases e : v x <;> simp [e]
      _ = ∑ r, ∑ x, M b r x := sum_comm
      _ = _ := by simp [h.row]
  have hi : sideMass v (leafMass (M b)) =
      ((cellCap cap v : ℝ) - b.val) * p.p b := h.used b
  have ho : sideMass (fun x ↦ ¬v x) (leafMass (M b)) =
      (Fintype.card R - ((cellCap cap v : ℝ) - b.val)) * p.p b := by
    rw [sub_mul, ← hi, ← ht, add_sub_cancel_left]
  have hc : excess (fun x ↦ cap x * p.p b) (Function.swap (M b)) = 0 :=
    sum_eq_zero fun x _ ↦ max_eq_right (sub_nonpos.mpr (h.col b x))
  simp [branchViolation,matrixViolation,hi,ho,hc,rowError,h.row]

namespace LocalLaw
variable (L : LocalLaw cap R) (s : X → Prop)

/-- Restrict the count law to its possible indices. No normalization is needed. -/
def countBlock : Law (CountIndex cap s (Fintype.card R)) where
  p b := (L.countLaw s).p b.val
  nn b := (L.countLaw s).nn b.val
  total := (sum_possible _ (L.impossible s)).symm.trans (L.countLaw s).total

theorem extend_countBlock : extendCounts (L.countBlock s) = L.countLaw s := by
  apply Law.ext_p
  intro b
  by_cases h : PossibleCount cap s (Fintype.card R) b
  · simp [extendCounts,h,countBlock]
  simp [extendCounts,h,L.impossible s b h]

/-- The law on count-site pairs is the joint table of a single row. -/
def jointBlock (r : R) : Law (CountIndex cap s (Fintype.card R) × X) where
  p j := L.joint s j.1.val r j.2
  nn j := (L.branches s).nonneg _ _ _
  total := by
    rw [Fintype.sum_prod_type]
    simp only [(L.branches s).row]
    exact (L.countBlock s).total

theorem sum_jointBlock (r : R) (x : X) :
    ∑ b, (L.jointBlock s r).p (b,x) = L.marginal r x := by
  rw [← L.sum_joint s]
  symm
  exact sum_possible (t := Fintype.card R) _
    (fun b hb ↦ (L.branches s).zero (L.impossible s b hb) r x)

end LocalLaw

namespace SeparateLaws
variable {cell : V → X → Prop} {n : ℕ} (D : SeparateLaws cap cell R) (T : LiftTree V (Fin n))

/-- Encode all vertices, including the root, by count and row blocks. -/
def encode : CountCoordinates cap cell R where
  μ := D.μ
  count v := (D.law v).countBlock (cell v)
  branch v := (D.law v).jointBlock (cell v)

theorem encode_tails : D.encode.tails = D.tails := by
  funext v k
  change countTail ((D.law v).countBlock (cell v)) k = _
  rw [countTail_eq,LocalLaw.extend_countBlock]
  rfl

theorem encode_tree : D.encode.tree T = D.tree T := by
  rw [CountCoordinates.tree,tree,D.encode_tails]

theorem encode_marginal (w : V) : D.encode.marginal w = (D.law w).marginal :=
  funext fun r ↦ funext fun x ↦ (D.law w).sum_jointBlock (cell w) r x

theorem encode_violationAt (w : V) : D.encode.violationAt w = 0 :=
  sum_eq_zero fun b _ ↦ ((D.law w).branches (cell w)).violation_zero b.val

variable [Fintype V]

theorem encode_E : D.encode.E T = D.E T := by
  unfold CountCoordinates.E
  simp only [D.encode_marginal]
  rfl

theorem encode_violation : D.encode.violation T = 0 :=
  sum_eq_zero fun w _ ↦ D.encode_violationAt w

/-- Every system of separate laws has an exact unpenalized representation.
Tree equality includes all padded tail slots and the deterministic root mass. -/
theorem encode_exact :
    D.encode.μ = D.μ ∧ D.encode.tails = D.tails ∧ D.encode.tree T = D.tree T ∧
      (∀ w, D.encode.marginal w = (D.law w).marginal) ∧
      D.encode.E T = D.E T ∧ D.encode.violation T = 0 :=
  ⟨rfl,D.encode_tails,D.encode_tree T,D.encode_marginal,D.encode_E T,D.encode_violation T⟩

end SeparateLaws
end OnlineMetricMatching.PathAllocation
