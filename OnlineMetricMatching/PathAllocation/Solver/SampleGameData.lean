module

public import OnlineMetricMatching.PathAllocation.Service.EnvelopeData
public import OnlineMetricMatching.PathAllocation.Solver.GameProduct
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdates
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.RewardPlanesAffine

/-! The product game for a single service step on a sampled tree. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame

open SampleTree (depth)
open SampleParameters (beta delta rho)
open scoped Classical

/-- Prefix data before serving row `r`. The inventory is measured in real units. -/
structure Data (X R : Type) [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R] (n k : ℕ) where
  D : SiteMetric X
  ω : Tape X (n+1)
  m : ℕ
  cap : X → ℕ
  xs : R → X
  r : R
  charge : R → X → ℝ
  B₁ : ℝ
  B₂ : ℝ
  S : Finset X
  z : X → ℝ

namespace Data
variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : Data X R n k)

abbrev H := SampleTree.H G.D G.ω

abbrev I := GameProduct.I G.cap G.H.cell R (SampleMenu.O R n k)

/-- The service-independent payoff on the three groups of coordinates. -/
def offsetAt (C : CountCoordinates G.cap G.H.cell R) (s : G.H.Vertex → Bool → ℝ)
    (b : FlowCoordinates.Point G.H.Vertex (SampleMenu.O R n k)) : ℝ :=
  let T₀ := SampleLift.base G.D G.ω G.m
  let T := C.tree T₀
  let A := G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs C.μ) G.S
  let f := G.H.signPrice s
  liftValue T A (beta k) (delta k) (rho k) f (FlowCoordinates.decode A b) -
    (∑ x, G.z x * f (G.H.leaf x)) - (∑ r, (C.μ r).avg (G.charge r)) -
    (Fintype.card R : ℝ) * G.B₁ * C.E T₀ -
    G.B₂ * (C.violation T₀ + FlowCoordinates.violation T A b)

/-- Only valid points are evaluated during updates. -/
def offset (u : Updates.Point G.I) : ℝ :=
  if hu : Updates.IsPoint u then
    G.offsetAt (GameProduct.counts u hu) (GameProduct.sign u) (GameProduct.flow u)
  else 0

theorem offset_eq {u : Updates.Point G.I} (hu : Updates.IsPoint u) :
    G.offset u = G.offsetAt (GameProduct.counts u hu) (GameProduct.sign u)
      (GameProduct.flow u) := dite_eq_left hu

def slope (u : Updates.Point G.I) (s : ↥G.S) : ℝ :=
  G.H.signPrice (GameProduct.sign u) (G.H.leaf s) +
    G.H.dist (G.H.leaf (G.xs G.r)) (G.H.leaf s) / 2

/-- Only the smooth pure payoff uses the mixture with the uniform point. -/
def game (old τ η mag γ : ℝ) : Updates.Game G.I ↥G.S where
  offset := G.offset
  slope := G.slope
  smooth s u := G.offset (Planes.mix γ u) + G.slope (Planes.mix γ u) s
  old := old
  τ := τ
  η := η
  G := mag

end Data
end OnlineMetricMatching.PathAllocation.SampleGame
