module

public import OnlineMetricMatching.PathAllocation.Solver.GameExpansion

/-!
# Centered forms in the sampled game

`game_centered` records the affine source of each form in the three tables.
`Canonical.coeff` then reads any coordinate from just two observations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayAtom

open Finset Updates Planes AffineTests
open scoped Classical

variable {B : Type} {I : B → Type} [Fintype B] [∀ j, Fintype (I j)]

/-- A canonical representative of a function affine on the product. -/
def Canonical (f : Form I) : Prop :=
  ∃ F : Point I → ℝ, AffineTests.Affine F ∧ f = canonical F

/-- All the affine arguments used by the atom have canonical representatives. -/
def Centered : Atom I → Prop
  | .affine f | .negAbs f | .negPos f => Canonical f
  | .tail _ f g | .offer _ _ f g => Canonical f ∧ Canonical g

/-- Only the two on-domain evaluations are used in the coefficient formula. -/
theorem Canonical.coeff [∀ j, Nonempty (I j)] {f : Form I} (h : Canonical f)
    (b : B) (i : I b) : f.eval (probe b i) - f.eval (uniform I) = f.coeff b i := by
  obtain ⟨F, hF, rfl⟩ := h
  rw [hF.eval_canonical (probe_valid b i), hF.eval_canonical uniform_valid]
  rfl

private theorem from_affine {F : Point I → ℝ} (hf : AffineTests.Affine F) :
    Canonical (canonical F) := ⟨F, hf, rfl⟩

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ}

section Matrix

open MatrixAtoms

variable (G : SampleGame.Data X R n k)

theorem matrix_centered (j : Ix G) : Centered (a G j) := by
  rcases j with ⟨w, r, x⟩ | ⟨w, i, r | x | d⟩
  · exact from_affine (gap_affine G w r x)
  · exact from_affine (row_affine G w i r)
  · exact from_affine (site_affine G w i x)
  · exact from_affine (group_affine G w i d)

end Matrix

/-- All three tables use the same coefficient formula. -/
theorem game_centered (G : SampleGame.Data X R (topLevel k) k) (s : ↥G.S)
    (j : GameExpansion.Ix G) : Centered (GameExpansion.a G s j) := by
  rcases j with j | j | j
  · rcases j with ⟨v,i | i⟩ | x | ⟨r,x⟩ | t
    · exact ⟨from_affine (TreeAtoms.affine_prob G v i), from_affine (TreeAtoms.affine_inc G v)⟩
    · exact from_affine (TreeAtoms.affine_prob G v i).neg
    · exact from_affine (TreeAtoms.affine_inventory G x)
    · exact from_affine (TreeAtoms.affine_cost G r x)
    · exact from_affine (TreeAtoms.affine_service G s)
  · exact matrix_centered G j
  · rcases j with ⟨e, ⟨o,i⟩ | m⟩
    · exact ⟨from_affine (FlowAtoms.pathMass_affine G e.val o i),
        from_affine (FlowAtoms.price_affine G e.val i)⟩
    · exact from_affine (FlowAtoms.margin_affine G e m)

end OnlineMetricMatching.PathAllocation.ArrayAtom
