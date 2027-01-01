module

public import OnlineMetricMatching.PathAllocation.Lift.SampleLift
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParameters

/-! A pointwise upper bound on the sampled game with separate assignment laws. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Envelope

open SampleTree (H depth)
open SampleMenu (O)
open SampleParameters (beta delta rho)
open SampleLift (tree state base)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R] {n : ℕ}

/-- Test every price and feasible allocation directly. The inventory is in real units. -/
def Upper (D : SiteMetric X) (ω : Tape X (n+1)) (m k : ℕ) (cap : X → ℕ)
    (xs : R → X) (charge : R → X → ℝ) (B₁ : ℝ) (S : Finset X) (z : X → ℝ) (p : ℝ) : Prop :=
    ∀ (laws : SeparateLaws cap (H D ω).cell R) (f : (H D ω).Vertex → ℝ)
      (y : (H D ω).Vertex → O R n k → (H D ω).Vertex → (H D ω).Vertex → ℝ),
      PriceLip (H D ω).dist f →
      LiftPlans (tree D ω m laws) (state D ω k (depth k) xs laws S) y →
      liftValue (tree D ω m laws) (state D ω k (depth k) xs laws S)
        (beta k) (delta k) (rho k) f y - (∑ x, z x * f ((H D ω).leaf x)) -
        (∑ r, (laws.μ r).avg (charge r)) -
        (Fintype.card R : ℝ) * B₁ * laws.E (base D ω m) ≤ p

end OnlineMetricMatching.PathAllocation.Envelope
