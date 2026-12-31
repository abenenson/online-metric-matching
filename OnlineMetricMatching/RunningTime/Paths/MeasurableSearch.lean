module

public import OnlineMetricMatching.RunningTime.Paths.ComparisonBranches
public import OnlineMetricMatching.RunningTime.PathOperations

/-!
# Measurability of the computed path

Every proposed change adds a measurable increment to its previous key.
At a fixed old assignment the owner tests do not depend on the prices.
Induction over the materialized tables and the incumbent therefore
preserves the comparison branches for arbitrary measurable costs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Branches

variable {Ω : Type} [MeasurableSpace Ω] {n k : ℕ}
  {C : Ω → Fin n → Fin k → ℝ} {w : Ω → Fin k → ℝ}
  (hc : ∀ i s, Measurable fun ω ↦ C ω i s) (hw : ∀ s, Measurable fun ω ↦ w ω s)
  (a : Fin n → Fin k)

include hc in
lemma table_labels (r : ℕ) (s : Fin k) :
    Labelled (fun ω ↦ (table (C ω) a r).get s) := by
  induction r generalizing s with
  | zero =>
    simp only [table_zero,initial]
    split
    · exact missing
    exact known measurable_const _
  | succ r ih =>
    simp only [table_next,relax]
    cases owner a s with
    | none => exact ih s
    | some l =>
      apply compare (ih s)
      unfold row
      apply scan_labels
      intro t
      apply (ih t).bind (fun ω q ↦ q.map (advance (C ω) a l.data t))
      rintro _ (rfl|⟨p,v,hv,rfl⟩)
      · exact missing
      exact known (hv.add ((hc l.data t).sub (hc l.data (a l.data))))
        (p.1,update p.2 l.data t)

include hc hw in
lemma last_labels (r : ℕ) :
    Labelled (fun ω ↦ lastScan (w ω) (table (C ω) a r)) := by
  unfold lastScan
  apply scan_labels
  intro s
  apply (table_labels hc a r s).bind (fun ω q ↦ q.map (finish (w ω) s))
  rintro _ (rfl|⟨p,v,hv,rfl⟩)
  · exact missing
  exact known ((hw s).add hv) (⟨push s p.2,p.1⟩ : Output n k)

include hc hw in
lemma layer_labels (r : ℕ) : Labelled (fun ω ↦ (layers (C ω) (w ω) a r).2) := by
  induction r with
  | zero => exact last_labels hc hw a 0
  | succ r ih =>
    simp only [layers_next]
    exact compare ih (last_labels hc hw a (r+1))

include hc hw in
lemma search_labels : Labelled (fun ω ↦ solve (C ω) (w ω) a) :=
  layer_labels hc hw a n

end Branches

end OnlineMetricMatching.RunningTime.Paths
