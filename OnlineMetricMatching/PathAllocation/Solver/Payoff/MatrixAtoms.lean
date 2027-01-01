module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.AffineTests

/-!
# Count penalties as a finite sum of planes

`value_eq` recovers the discrepancy and branch penalties. Each branch reads the
joint row entries directly, even when the prescribed branch probability vanishes.
Only the two group tests use the cell mask.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Finset Updates Planes AffineTests
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

namespace MatrixAtoms

/-- Only nonroot vertices contribute penalties. -/
abbrev Edge := ↥(SampleLift.base G.D G.ω G.m).edges

/-- Impossible counts have no simplex coordinate and no penalty. -/
abbrev Count (v : G.H.Vertex) := CountIndex G.cap (G.H.cell v) (Fintype.card R)

/-- A discrepancy slot or a branch test (row, site, inside, outside). -/
abbrev Ix := (Edge G × R × X) ⊕ (Σ v : Edge G, Count G v × (R ⊕ X ⊕ Bool))

/-- The prefix length multiplies only the discrepancy. -/
def c : Ix G → ℝ := Sum.elim (fun _ ↦ Fintype.card R * G.B₁) (fun _ ↦ G.B₂)

variable (v : G.H.Vertex) (b : Count G v)

/-- Joint mass in a count slice. -/
def entry (r : R) (x : X) (u : Point G.I) := GameProduct.branch u v r (b, x)

/-- The marginal is obtained by forgetting the count. -/
def gap (r : R) (x : X) (u : Point G.I) :=
  (∑ i, entry G v i r x u) - GameProduct.common u r x

/-- Row equality test. -/
def row (r : R) (u : Point G.I) :=
  (∑ x, entry G v b r x u) - GameProduct.count u v b

/-- Leaf capacity test. -/
def site (x : X) (u : Point G.I) :=
  (∑ r, entry G v b r x u) - G.cap x * GameProduct.count u v b

/-- Inside and outside use complementary masks and prescribed totals. -/
def group (inside : Bool) (u : Point G.I) :=
  let used := (cellCap G.cap (G.H.cell v) : ℝ) - b.val.val
  let mask := if inside then G.H.cell v else fun x ↦ ¬G.H.cell v x
  sideMass mask (fun x ↦ ∑ r, entry G v b r x u) -
    (if inside then used else Fintype.card R - used) * GameProduct.count u v b

/-- Only the row test imposes equality within a branch. -/
def branchAtom : R ⊕ X ⊕ Bool → Atom G.I
  | .inl r => .negAbs (canonical (row G v b r))
  | .inr (.inl x) => .negPos (canonical (site G v b x))
  | .inr (.inr d) => .negPos (canonical (group G v b d))

/-- Canonical affine forms for the entire matrix part. -/
def a : Ix G → Atom G.I
  | .inl (w, r, x) => .negAbs (canonical (gap G w r x))
  | .inr ⟨w, i, j⟩ => branchAtom G w i j

/-- Penalty atoms have no domain restrictions on their arguments. -/
theorem valid (j : Ix G) : (a G j).Valid := by
  rcases j with ⟨w, r, x⟩ | ⟨w, i, r | x | d⟩ <;> trivial

end MatrixAtoms

open MatrixAtoms

variable (v : G.H.Vertex) (b : Count G v)

namespace ArrayAtom

theorem entry_affine (r : R) (x : X) : Affine (entry G v b r x) :=
  Affine.coord (I := G.I) (.branch v r) (b, x)

theorem gap_affine (r : R) (x : X) : Affine (gap G v r x) :=
  (Affine.sum univ (f := fun i ↦ entry G v i r x) fun i _ ↦ entry_affine G v i r x).sub
    (Affine.coord (I := G.I) (.common r) x)

private theorem count_affine : Affine (I := G.I) (fun u ↦ GameProduct.count u v b) :=
  Affine.coord (I := G.I) (.count v) b

theorem row_affine (r : R) : Affine (row G v b r) :=
  (Affine.sum univ (f := entry G v b r) fun x _ ↦ entry_affine G v b r x).sub
    (count_affine G v b)

private theorem leaf_affine (x : X) :
    Affine (fun u ↦ ∑ r, entry G v b r x u) :=
  Affine.sum univ (f := fun r ↦ entry G v b r x) fun r _ ↦ entry_affine G v b r x

theorem site_affine (x : X) : Affine (site G v b x) :=
  (leaf_affine G v b x).sub ((count_affine G v b).smul (G.cap x))

theorem group_affine (d : Bool) : Affine (group G v b d) := by
  let mask := if d then G.H.cell v else fun x ↦ ¬G.H.cell v x
  let used := (cellCap G.cap (G.H.cell v) : ℝ) - b.val.val
  exact (Affine.sum univ
    (f := fun x u ↦ (∑ r, entry G v b r x u) * mark (mask x))
    fun x _ ↦ (leaf_affine G v b x).mul_const _).sub
      ((count_affine G v b).smul (if d then used else Fintype.card R - used))

end ArrayAtom

namespace MatrixAtoms

open ArrayAtom

variable [∀ i, Nonempty (G.I i)] {u : Point G.I}

private theorem branch_sum (hu : IsPoint u) :
    (∑ j, (branchAtom G v b j).eval u) =
      -branchViolation G.cap (G.H.cell v) b.val (GameProduct.count u v b)
        ((GameProduct.counts u hu).matrix v b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [branchAtom, Atom.eval, (row_affine G v b _).eval_canonical hu,
    (site_affine G v b _).eval_canonical hu, (group_affine G v b _).eval_canonical hu,
    sum_neg_distrib, ← neg_add, branchViolation, matrixViolation, add_assoc]
  rfl

/-- Exact value on every product point, without imposing any matrix constraints. -/
theorem value_eq (hu : IsPoint u) :
    value (c G) (a G) u =
      let T₀ := SampleLift.base G.D G.ω G.m
      let C := GameProduct.counts u hu
      (-(Fintype.card R : ℝ) * G.B₁ * C.E T₀ - G.B₂ * C.violation T₀) := by
  rw [value, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, c, Sum.elim_inl, Sum.elim_inr, a,
    ← mul_sum, branch_sum G _ _ hu]
  simp only [Atom.eval, (gap_affine G _ _ _).eval_canonical hu,
    sum_neg_distrib, mul_neg, neg_mul, sub_eq_add_neg, CountCoordinates.E,
    CountCoordinates.violation, ← sum_coe_sort (SampleLift.base G.D G.ω G.m).edges]
  rfl

end MatrixAtoms

end OnlineMetricMatching.PathAllocation
