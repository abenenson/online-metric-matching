module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.FlowAtomsForms

/-!
# Routed rewards and two families of flow penalties

Each real edge has the full offer-by-step table, followed by its offer
and terminal margins. All three families use the same decoded flows.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FlowAtoms

open Finset Updates Planes AffineTests
open SampleTree (depth)
open SampleParameters (beta delta rho)
open SampleMenu (O)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

abbrev Slot := (O R n k × (G.H.Vertex ⊕ X)) ⊕ (O R n k ⊕ G.H.Vertex)
abbrev Ix := Edge G × Slot G

def factor (v : G.H.Vertex) := 8 * beta k * rho k ^ (fixed G).count v

def step (v : G.H.Vertex) (i : G.H.Vertex ⊕ X) :=
  let L := (fixed G).routes v
  liftCoeff (delta k) (L.level i) * L.len i

def c (j : Ix G) : ℝ :=
  match j.2 with
  | .inl p => factor G j.1.val * step G j.1.val p.2
  | .inr _ => G.B₂

def a (j : Ix G) : Atom G.I :=
  match j.2 with
  | .inl p => .offer (delta k) (((fixed G).routes j.1.val).weight p.1)
      (canonical (pathMass G j.1.val p.1 p.2)) (canonical (price G j.1.val p.2))
  | .inr m => .negPos (canonical (margin G j.1 m))

variable [∀ b, Nonempty (G.I b)] {u : Point G.I}

/-- Offer atoms use the actual step quotes and route flows. -/
theorem reward_eq (hu : IsPoint u) (e : Edge G) (μ : R → RowCharge.Law X) :
    (∑ p : O R n k × (G.H.Vertex ⊕ X),
      c G (e, .inl p) * (a G (e, .inl p)).eval u) =
    factor G e.val * ((state G μ).routes e.val).reward (delta k)
      (G.H.signPrice (GameProduct.sign u))
      (FlowCoordinates.decode (state G μ) (GameProduct.flow u) e.val) := by
  rw [LiftRoutes.reward, routeReward, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [a, c, Atom.eval, (pathMass_affine G e.val p.1 p.2).eval_canonical hu,
    (price_affine G e.val p.2).eval_canonical hu, pathMass_eq G e.val p.1 p.2 μ,
    price_eq G e.val p.2 μ, step, mul_assoc]
  rfl

/-- The terminal sum ranges over all vertices, even when a terminal has no flow. -/
theorem penalties_eq (hu : IsPoint u) (e : Edge G) :
    let C := GameProduct.counts u hu
    let A := state G C.μ
    (∑ j : O R n k ⊕ G.H.Vertex,
      c G (e, .inr j) * (a G (e, .inr j)).eval u) =
    -(G.B₂ * flowViolation (A.routes e.val).cap (C.tree (base G)).mean
      (collapse (FlowCoordinates.decode A (GameProduct.flow u) e.val))) := by
  dsimp only
  simp only [a, c, Atom.eval, fun j ↦ (margin_affine G e j).eval_canonical hu,
    mul_neg, sum_neg_distrib, ← mul_sum]
  rw [Fintype.sum_sum_type, flowViolation, excess, excess, decode_fixed]
  simp only [margin, supply_eq G _ e hu, demand_eq G _ hu]
  rfl

/-- The routed part of the offset, with no count penalties or tail rewards. -/
theorem value_eq (hu : IsPoint u) :
    let C := GameProduct.counts u hu
    let T := C.tree (SampleLift.base G.D G.ω G.m)
    let A := G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs C.μ) G.S
    let f := G.H.signPrice (GameProduct.sign u)
    let y := FlowCoordinates.decode A (GameProduct.flow u)
    Planes.value (c G) (a G) u =
      (∑ v ∈ T.edges, 8 * beta k * rho k ^ A.count v *
        (A.routes v).reward (delta k) f (y v)) -
      G.B₂ * FlowCoordinates.violation T A (GameProduct.flow u) := by
  intro C T A f y
  rw [Planes.value, Fintype.sum_prod_type, FlowCoordinates.violation, mul_sum,
    ← sum_sub_distrib, ← Finset.sum_coe_sort T.edges]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_sum_type, reward_eq G hu e C.μ, penalties_eq G hu e, sub_eq_add_neg]
  rfl

end OnlineMetricMatching.PathAllocation.FlowAtoms
