module

public import OnlineMetricMatching.RunningTime.Paths.MeasurableSearch

/-!
# Observable recommendations for all feasible histories

After discarding the accumulated cost, both assignments are constant
on each measurable branch. In particular all tests of the actual
guide action are measurable, for any fixed history and at all ties,
without a comparison table over all injections.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Branches
open Work
variable {Ω : Type} [MeasurableSpace Ω] {n k : ℕ}

abbrev Pairing (n k : ℕ) := (Fin n → Fin k) × (Fin n → Fin k)

def pairing (C : Fin n → Fin k → ℝ) : Option (Pairing n k) :=
  (execute C).value.map (fun p ↦ (p.best,p.run))

def transition (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) :
    Option (Pairing n k) → Option (Pairing (n+1) k)
  | none => none
  | some p => (solve C w p.1).map fun e ↦ (e.data.best,push e.data.fresh p.2)

lemma pairing_next (C : Fin (n+1) → Fin k → ℝ) :
    pairing C = transition (Fin.tail C) (C 0) (pairing (Fin.tail C)) := by
  simp only [pairing,execute,thenDo]
  cases (execute (Fin.tail C)).value with
  | none => rfl
  | some p =>
    simp only [arrive,thenDo,pureCost,search_value,Option.map_some,transition]
    cases solve (Fin.tail C) (C 0) p.best <;> rfl

def Fixed {α : Type} (g : Ω → α) := ∃ a, g = fun _ ↦ a

lemma pairing_pieces (C : Ω → Fin n → Fin k → ℝ)
    (hc : ∀ i s, Measurable fun ω ↦ C ω i s) :
    Pieces Fixed (fun ω ↦ pairing (C ω)) := by
  induction n with
  | zero => exact .leaf ⟨some (Fin.elim0,Fin.elim0),rfl⟩
  | succ n ih =>
    have ht : ∀ i s, Measurable fun ω ↦ Fin.tail (C ω) i s := fun i ↦ hc i.succ
    simp only [pairing_next]
    apply (ih _ ht).bind (fun ω ↦ transition (Fin.tail (C ω)) (C ω 0))
    rintro _ ⟨_|p,rfl⟩
    · exact .leaf ⟨none,rfl⟩
    apply (search_labels ht (hc 0) p.1).bind
      (fun _ o ↦ o.map fun e ↦ (e.data.best,push e.data.fresh p.2))
    rintro _ (rfl|⟨q,_,_,rfl⟩)
    · exact .leaf ⟨none,rfl⟩
    exact .leaf ⟨some (q.best,push q.fresh p.2),rfl⟩

lemma optimize_event (C : Ω → Fin n → Fin k → ℝ)
    (hc : ∀ i s, Measurable fun ω ↦ C ω i s) (h : n ≤ k) (A : Pairing n k → Prop) :
    MeasurableSet {ω | A ((optimize (C ω) h).best,(optimize (C ω) h).run)} := by
  have ht := (pairing_pieces C hc).event (fun o ↦ ∃ p, o = some p ∧ A p) (by
    rintro _ ⟨p,rfl⟩
    exact MeasurableSet.const _)
  simpa [pairing,execute_value _ h,snapshot] using ht

end Branches

theorem guide_event {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] {k n : ℕ}
    (v : Fin k → X) {θ : Ω → X → ℝ} (hm : ∀ y, Measurable fun ω ↦ θ ω y)
    (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) (A : (Fin n → Fin k) → Prop) :
    MeasurableSet {ω | A ((rule (pricedEdge v (θ ω))).run x h)} :=
  Branches.optimize_event (fun ω ↦ pricedEdge v (θ ω) ∘ x)
    (fun _ s ↦ measurable_const.add (hm (v s))) (by simpa using h) (fun p ↦ A p.2)

end OnlineMetricMatching.RunningTime.Paths
