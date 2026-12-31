module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Tape

/-!
# Replay input to matrix input

The saved history is newest first in the mathematical model. Its RAM
address is chronological. Reversing the index twice gives the local
label for the current row. The net headers fit below the output region
by the geometry dimension bounds.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

open Competition
open Geometry (Input addr stride)
open Tree.Plan (clamp)

variable {S : Type} [Fintype S] {D : Input k X S} {nets : Nets X}
  {e : Coord k nets (Private k) ↪ Fin T} {ω : Tape T} {r : ↥(guides k)}

lemma header_limit (D : Input k X S) (nets : Nets X) (y : X) (hj : j ≤ L k) :
    D.header y j + 2 + (Winners.row D nets y j).len ≤ addr k 239 0 := by
  have he := (Winners.models D nets y j).len
  have hh := Nat.mul_le_mul_right (k+2) (D.row_lt y hj)
  rw [Nat.succ_mul] at hh
  have ht := (Nat.mul_le_mul_left (Geometry.dim k * Geometry.dim k)
    D.bounds.1).trans (Geometry.dim_cube k)
  unfold Geometry.Input.header Geometry.Input.start addr
  omega

lemma Snapshot.inputs (h : Snapshot D nets e ω r x s) :
    Inputs (onTape D nets e ω r) (copies D) x s := by
  have hc := h.localInput
  have h₁ := hc.pointers 85 (.inl rfl)
  have h₂ := hc.pointers 87 (.inr (.inl rfl))
  have hs := h.length.trans D.copies
  have hm : Fintype.card S * Fintype.card S ≤ stride k :=
    (Nat.mul_le_mul (D.size.trans (by have := D.bounds; omega))
      (D.size.trans (by have := D.bounds; omega))).trans (Geometry.dim_square k)
  refine ⟨h.tableInputs,⟨h.valid,hc.rows,h.length,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [h₁]; unfold Doubling.slot; omega
  · rw [h₁]
    change Doubling.slot k 29 40 85 + n ≤ Doubling.slot k 29 40 96
    unfold stride at hs
    unfold Doubling.slot
    omega
  · rw [h₂]; unfold Doubling.slot; omega
  · rw [h₂]
    change Doubling.slot k 29 40 87 + _ ≤ Doubling.slot k 29 40 96
    unfold stride at hm
    unfold Doubling.slot
    omega
  · intro i
    obtain ⟨a,ha,hl⟩ := hc.requests i.rev
    exact ⟨D.order a,by simp [copies,ha],by simpa using hl⟩
  · intro i j
    simpa [copies] using hc.metric (D.order.symm i) (D.order.symm j)
  · intro i j hj
    have hl := Nat.le_of_lt_succ (mem_range.mp hj)
    refine ⟨Winners.row D nets (copies D i) j,Winners.listed D nets (copies D i) j,
      Winners.models D nets _ _,Winners.read D nets h.geometry _ hl,?_⟩
    have he := onTape_slot (D := D) (nets := nets) (e := e) (ω := ω) (r := r) 230 0
    rw [Nat.add_zero] at he
    rw [he]
    exact header_limit D nets _ hl

lemma protected_below (h₁ : i < 96 ∨ 159 < i) (h₂ : i < 231 ∨ 233 < i)
    (hi : i < addr k 239 0) : Protected (onTape D nets e ω r) i := by
  have he := onTape_slot (D := D) (nets := nets) (e := e) (ω := ω) (r := r) 230 0
  rw [Nat.add_zero] at he
  have ht : i < slot (onTape D nets e ω r) 230 := hi.trans_eq he.symm
  refine ⟨⟨⟨h₁,h₂⟩,.inl ht,.inl ?_,.inl ?_⟩,.inl ?_⟩ <;> unfold slot at * <;> omega

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
