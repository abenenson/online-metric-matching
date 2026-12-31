module

public import OnlineMetricMatching.RunningTime.Paths.Relaxation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable comparisons with a fixed tie convention

A finite comparison computation has measurable branches. At each leaf
a reachable label has a measurable real key and a fixed discrete payload.
This representation handles missing labels and persistent equalities
without assuming that a tie has probability zero.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Branches
open MeasureTheory
variable {Ω α β : Type} [MeasurableSpace Ω] {m : ℕ}

inductive Pieces (P : (Ω → α) → Prop) : (Ω → α) → Prop
  | leaf {f : Ω → α} (hf : P f) : Pieces P f
  | branch {f g : Ω → α} (p : Ω → Prop) [DecidablePred p]
      (hp : MeasurableSet {ω | p ω}) (hf : Pieces P f) (hg : Pieces P g) :
      Pieces P (fun ω ↦ if p ω then f ω else g ω)

variable {P : (Ω → α) → Prop} {Q : (Ω → β) → Prop} {f : Ω → α}

lemma Pieces.bind (h : Pieces P f) (F : Ω → α → β)
    (hl : ∀ g, P g → Pieces Q (fun ω ↦ F ω (g ω))) :
    Pieces Q (fun ω ↦ F ω (f ω)) := by
  induction h with
  | leaf hf => exact hl _ hf
  | branch p hp _ _ ih ig =>
    simpa only [apply_ite (F _)] using Pieces.branch p hp ih ig

lemma Pieces.event (h : Pieces P f) (A : α → Prop)
    (hl : ∀ g, P g → MeasurableSet {ω | A (g ω)}) : MeasurableSet {ω | A (f ω)} := by
  induction h with
  | leaf hf => exact hl _ hf
  | @branch f g p _ hp _ _ ih ig =>
    have he : {ω | A (if p ω then f ω else g ω)} =
        ({ω | p ω} ∩ {ω | A (f ω)}) ∪ ({ω | p ω}ᶜ ∩ {ω | A (g ω)}) := by
      ext ω
      by_cases h : p ω <;> simp [h]
    rw [he]
    exact (hp.inter ih).union (hp.compl.inter ig)

def Atomic (f : Ω → Option (Entry α)) : Prop :=
  f = (fun _ ↦ none) ∨ ∃ (a : α) (v : Ω → ℝ), Measurable v ∧ f = fun ω ↦ some ⟨v ω,a⟩

abbrev Labelled (f : Ω → Option (Entry α)) := Pieces Atomic f

lemma missing : Labelled (fun _ : Ω ↦ (none : Option (Entry α))) :=
  .leaf (.inl rfl)

lemma known {v : Ω → ℝ} (hv : Measurable v) (a : α) :
    Labelled (fun ω ↦ some (⟨v ω,a⟩ : Entry α)) := .leaf (.inr ⟨a,v,hv,rfl⟩)

lemma compare {a b : Ω → Option (Entry α)} (ha : Labelled a) (hb : Labelled b) :
    Labelled (fun ω ↦ prefer (a ω) (b ω)) := by
  apply ha.bind (fun ω x ↦ prefer x (b ω))
  rintro _ (rfl|⟨x,u,hu,rfl⟩)
  · exact hb
  apply hb.bind (fun ω y ↦ prefer (some ⟨u ω,x⟩) y)
  rintro _ (rfl|⟨y,v,hv,rfl⟩)
  · exact known hu x
  exact Pieces.branch (fun ω ↦ v ω < u ω) (measurableSet_lt hv hu) (known hv y) (known hu x)

lemma scan_labels {g : Ω → Fin m → Option (Entry α)}
    (h : ∀ i, Labelled (fun ω ↦ g ω i)) : Labelled (fun ω ↦ scan (g ω)) := by
  induction m with
  | zero => exact missing
  | succ m ih =>
    exact compare (h 0) (ih (g := fun ω ↦ Fin.tail (g ω)) (fun i ↦ h i.succ))

end Branches

end OnlineMetricMatching.RunningTime.Paths
