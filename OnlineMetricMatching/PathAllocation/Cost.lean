module

public import OnlineMetricMatching.PathAllocation.Service.ConcreteEngine
public import OnlineMetricMatching.PathAllocation.Transfer.EngineSupply

/-!
# Expected cost of path allocation

`matchingBound` uses the concrete engine in each component's scan order.
`matchingBoundExplicit` displays the choice of lottery before the request history.
-/

public section
namespace OnlineMetricMatching.PathAllocation

/-- Path allocation satisfies the cost guarantee in every metric space. -/
theorem matchingBound : MatchingBound :=
  EngineSupply.matchingBound fun _ hk X _ _ _ _ ↦ ⟨ConcreteEngine.engine X hk⟩

/-- One lottery per placement controls the expected cost of every feasible prefix. -/
theorem matchingBoundExplicit :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)),
          expected v p x h ≤
            C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower * opt v x :=
  matchingBound

end OnlineMetricMatching.PathAllocation
