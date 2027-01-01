module

public import OnlineMetricMatching.PathAllocation.Cost
public import OnlineMetricMatching.PathAllocation.ArrayTime

/-!
# Polynomial time for path allocation

`polynomialMatchingBoundExplicit` gives both tape guarantees for the same
program. `polynomialMatchingBound` packages its real-tape guarantee.
The finite lottery statements `matchingBound` and `matchingBoundExplicit`
are available from the cost proof alone.
-/

public section
namespace OnlineMetricMatching.PathAllocation

open RunningTime
open scoped BigOperators

/-- At each fixed sweep depth the driver works on all placements and histories.
Depth affects the running time, while the answers are copied before the sweep. -/
theorem ArrayTime.programAt_bounds (d : ℕ) :
    ∃ (A e : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
        let T := A * (k + 1)^e
        let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
        Solves (ArrayTime.programAt d) v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
          (∀ w, Realizes (ArrayTime.programAt d) v (FairTape.embed w) (R w)) ∧
          ∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
            (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x :=
  ArrayPolicy.fair_bounds_clean ArrayTime.large ArrayTime.budget_poly d

/-- The fixed program with full scratch clearing solves the matching problem
on real tapes and on uniform fair words of the same polynomial length.
One coefficient works in both expectations, including when the optimum is zero. -/
theorem polynomialMatchingBoundExplicit :
    ∃ (A e : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
        let T := A * (k + 1)^e
        let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
        Solves ArrayTime.program v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
          (∀ w, Realizes ArrayTime.program v (FairTape.embed w) (R w)) ∧
          ∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
            (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x :=
  ArrayTime.programAt_bounds ArrayTime.depth

/-- One polynomial-time real RAM program works on every metric space. -/
theorem polynomialMatchingBound : PolynomialMatchingBound := by
  obtain ⟨A, e, C, hC, h⟩ := polynomialMatchingBoundExplicit
  exact ⟨ArrayTime.program, A, e, C, hC, fun X _ k hk v ↦ (h X k hk v).1⟩

end OnlineMetricMatching.PathAllocation
