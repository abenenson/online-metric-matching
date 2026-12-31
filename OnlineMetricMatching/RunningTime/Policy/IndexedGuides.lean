module

public import OnlineMetricMatching.RunningTime.Paths.MeasurableGuide
public import OnlineMetricMatching.RunningTime.UniformCoins.SharedTape

/-!
# Guide recommendations in the physical copy order

A fixed numbering turns each auxiliary matching into an ordinary
matrix problem on finite indices. Decode the augmenting path outputs,
retaining both prefix optimality of the occupied copies and measurability
of the actual tie rule.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

open Competition Offers
variable {X S : Type} [Fintype S] {k n : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X}

def decode (f : S ≃ Fin (Fintype.card S)) (q : Rule X (Fin (Fintype.card S))) : Rule X S where
  run x h := f.symm ∘ q.run x (by simpa using h)
  legal _ _ := f.symm.injective.comp (q.legal _ _)
  past x y h := congrArg (fun a ↦ f.symm ∘ a) (q.past x y (by simpa using h))

variable [MetricSpace X] (v : S → X) (f : S ≃ Fin (Fintype.card S))

lemma guide_decode (w : X → ℝ) :
    Guides.Guide v w (decode f (Paths.rule (Paths.pricedEdge (v ∘ f.symm) w))) := by
  intro n x h
  obtain ⟨a,ha,hr,hmin⟩ := Paths.guide_rule (v ∘ f.symm) w x (by simpa using h)
  refine ⟨f.symm ∘ a,f.symm.injective.comp ha,?_,?_⟩
  · exact (Set.range_comp ..).trans ((congrArg (Set.image f.symm) hr).trans (Set.range_comp ..).symm)
  · intro b hb
    have hi := hmin (f ∘ b) (f.injective.comp hb)
    simpa [Guides.priced,cost] using hi

variable [Fintype X] (hk : Space k X) (hn : Valid k u σ N)
include hk hn

def recommendations : FamilyOfRules k N S := fun r ω ↦
  decode f (@Paths.rule X _ (@Paths.pricedEdge X _ (Auxiliary.metric hk hn r)
    (v ∘ f.symm) (θ u σ N r ω)))

theorem recommendations_optimal : Optimal (recommendations v f hk hn) hk hn v := by
  intro r ω
  exact @guide_decode X S _ (Auxiliary.metric hk hn r) v f _

theorem recommendations_observable (r : ↥(guides k)) :
    ObservableRule (recommendations v f hk hn r) := by
  intro n x h i a
  exact @Paths.guide_event (Sample k N) X _ (Auxiliary.metric hk hn r) _ _ (v ∘ f.symm)
    (θ u σ N r) (θ_meas u σ N r) x (by simpa using h) (fun y ↦ f.symm (y i) = a)

end OnlineMetricMatching.RunningTime.RAM
