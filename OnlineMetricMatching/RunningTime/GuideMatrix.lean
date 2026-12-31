module

public import OnlineMetricMatching.RunningTime.GuideMatrix.RequestRows

/-!
# The chronological matrix for one guide

`run_guideMatrix` fills the table expected by the augmenting path rule
from the normalized replay input, the geometry and the winning scores.
Its cost is polynomial in k alone by `guideMatrixTicks_poly`. The matrix
starts at policy slot 233, which is slot 242 relative to the metric base.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open SegmentGuides Competition
open Geometry (Input addr stride)

variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}
  {D : Input k X S} {nets : Nets X} {e : Coord k nets (Private k) ↪ Fin T}
  {r : ↥(guides k)} {x : Fin n → X} {s t : State} {ω : Tape T}

namespace GuideMatrix

/-- Registers and cells preserved across a complete guide computation. -/
def Preserved (k i : ℕ) :=
  (i < 96 ∨ 159 < i) ∧ (i < 231 ∨ 233 < i) ∧ (i < addr k 239 0 ∨ addr k 243 0 ≤ i)

lemma protected_of_preserved {i : ℕ} (h : Preserved k i) :
    Protected (onTape D nets e ω r) i := by
  rcases h with ⟨ha,hb,hl|hh⟩
  · exact protected_below ha hb hl
  refine ⟨⟨⟨ha,hb⟩,.inr ?_,.inr ?_,.inr ?_⟩,.inr ?_⟩ <;>
    simp only [onTape,Tables.slot,Doubling.slot,addr,stride] at hh ⊢ <;> omega

/-- The priced matrix in the original history order, stored chronologically. -/
structure Completed (h : Snapshot D nets e ω r x s) (t : State) : Prop where
  priced : ∀ (a : Fin n) (c : Fin (Fintype.card S)),
    t.real (addr k 242 (a.rev.val * Fintype.card S + c.val)) =
      @Paths.pricedEdge X (Fintype.card S) (Auxiliary.metric D.space h.valid r)
        (copies D) (θ D.u D.σ nets r (drawBlock e rates ω)) (x a) c
  nat : ∀ i, Preserved k i → t.nat i = s.nat i
  real : ∀ i, Preserved k i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma completed (h : Snapshot D nets e ω r x s)
    (ho : Outputs (onTape D nets e ω r) (copies D) x s t) : Completed h t := by
  refine ⟨?_,fun i hi ↦ ho.nat i (protected_of_preserved hi),
    fun i hi ↦ ho.real i (protected_of_preserved hi),ho.draws,ho.remaining⟩
  intro a c
  have he := ho.priced a c
  rw [Nat.add_assoc,onTape_slot] at he
  exact he

end GuideMatrix

def guideMatrixTicks (k : ℕ) := guideMatrixTime k (stride k)

theorem guideMatrixTicks_poly : Poly guideMatrixTicks :=
  guideMatrix_poly ((Poly.input.add (Poly.const 1)).pow 40)

/-- The cost matrix is exact on every tape, including endpoint draws and ties. -/
theorem run_guideMatrix (ports : Ports k T) (s : State)
    (h : GuideMatrix.Snapshot D nets e ports.tape r x s) :
    Exec ports guideMatrix s (guideMatrixTicks k) (GuideMatrix.Completed h) :=
  (guideMatrix_spec ports s h.inputs).post fun _ ho ↦ GuideMatrix.completed h ho

end OnlineMetricMatching.RunningTime.RAM
