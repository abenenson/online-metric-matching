module

public import OnlineMetricMatching.RunningTime.UniformCoins.Simultaneous

/-!
# Expected cost with deterministic last ties

The actual policy is a legal rule on every tape and has measurable
response events. Only the cost comparison uses almost-everywhere
equality. The representative lottery is taken from the actual policy,
so its rule and observable outputs include the chosen tie convention.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open Online
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k n t : ℕ}
  {B : Family k X}

open Offers Competition

variable (hk : Space k X) (hn : ∀ u σ, Valid k u σ (B u σ)) (v : S → X)
    (G : ∀ u σ, FamilyOfRules k (B u σ) S) (D : Layout B t) (rank : PrivateTree.Ranking S)
    (hm : ∀ u σ r, ObservableRule (G u σ r))
    (hg : ∀ u σ, Optimal (G u σ) hk (hn u σ) v)
    {J : Tape t → Rule X S} (ho : ObservableRule J)

include hm hg ho

theorem ranked_cost (he : J =ᵐ[tapeLaw t] uniformRule hk hn v G D rank)
    (x : Fin n → X) (h : n ≤ Fintype.card S) :
    (∫ ω, cost v x ((J ω).run x h) ∂tapeLaw t) ≤ normalizedRatio k * opt v x := by
  have hc := he.fun_comp (fun a : Rule X S ↦ cost v x (a.run x h))
  apply (integral_congr_ae hc).le.trans
  exact uniform_cost hk hn v G D rank hm hg x h ((observable_cost ho _ v x h).congr hc)

theorem ranked_lottery (he : J =ᵐ[tapeLaw t] uniformRule hk hn v G D rank) :
    ∃ p : Algorithm X S, Represents J p ∧ Competitive v p (normalizedRatio k) := by
  obtain ⟨p,hp⟩ := compressUniform _ ho
  refine ⟨p,hp,?_⟩
  intro n x h
  rw [← hp.cost_eq]
  exact ranked_cost hk hn v G D rank hm hg ho he x h

end OnlineMetricMatching.RunningTime
