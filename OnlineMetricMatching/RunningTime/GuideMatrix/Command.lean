module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Cost

/-!
# From guide geometry to the full matrix of priced edges

The command first computes all site prices and slopes, then loops over
the chronological requests and local copies. The postcondition preserves
all input data and the price tables for subsequent calls.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b : ℕ}
  {g : Tables.Guide k X} {v : Fin b → X} {x : Fin n → X}

namespace GuideMatrix

def Protected (g : Tables.Guide k X) (i : ℕ) :=
  Tables.Protected g i ∧ Tables.Outside g 233 i

structure Outputs (g : Tables.Guide k X) (v : Fin b → X) (x : Fin n → X)
    (s t : State) : Prop where
  costs : Finished g v x t
  ready : Ready g v x t
  nat : ∀ i, Protected g i → t.nat i = s.nat i
  real : ∀ i, Protected g i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

/-- Reindex the chronological matrix by the newest-first history. -/
theorem Outputs.priced {s t : State} (h : Outputs g v x s t) (r : Fin n) (c : Fin b) :
    t.real (Tables.slot g 233 + r.rev.val*b + c.val) =
      @Paths.pricedEdge X b (SegmentGuides.Auxiliary.metric h.ready.tables.space
        h.ready.data.valid g.r) v (Tables.priceVal g) (x r) c := by
  rw [h.costs,Fin.rev_rev]
  rfl

lemma Inputs.tick {s : State} (h : Inputs g v x s) : Inputs g v x s.tick :=
  ⟨h.tables.move (Tables.Kept.tick (n := 233) s) (by decide),
    h.data.move h.tables.toConfig (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)⟩

end GuideMatrix

/-- Fill slots 230 through 233 for one guide. -/
def guideMatrix := Cmd.seq guideTables GuideMatrix.matrix

def guideMatrixTime (k step : ℕ) :=
  1 + guideTablesTime k step + GuideMatrix.matrixTime k (Tables.limit k step)

theorem guideMatrix_spec (ports : Ports k T) (s : State) (h : GuideMatrix.Inputs g v x s) :
    Exec ports guideMatrix s (guideMatrixTime k g.step) (GuideMatrix.Outputs g v x s) := by
  apply Exec.seq (guideTables_spec ports s.tick h.tick.tables)
  intro t ht
  have hr := h.tick.ready ht
  apply (GuideMatrix.matrix_ok hr).post
  rintro u ⟨hu,hc⟩
  exact ⟨hc,hr.move hu,fun i hi ↦ (hu.nat i hi.1.1 hi.2).trans (ht.nat i hi.1),
    fun i hi ↦ (hu.real i hi.1.1 hi.2).trans (ht.real i hi.1),
    hu.draws.trans ht.draws,hu.remaining.trans ht.remaining⟩

theorem guideMatrix_poly {step : ℕ → ℕ} (hs : Poly step) :
    Poly (fun k ↦ guideMatrixTime k (step k)) :=
  ((Poly.const 1).add (guideTables_poly hs)).add
    (GuideMatrix.matrixTime_poly (GuideMatrix.limit_poly hs))

end OnlineMetricMatching.RunningTime.RAM
