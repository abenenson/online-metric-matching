module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.CountCoordinates

/-!
# Realizing sampled envelope tests

A single product point represents a normalized test for every service vector.
Both violations vanish there, including when some offer weights are zero.
The live set stays fixed while the service is subtracted from inventory.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame.Data

open Finset
open SampleTree (depth)
open SampleParameters (beta delta rho)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : Data X R n k)

/-- A service vector extended by zero outside the live set. -/
def extend (a : ↥G.S → ℝ) (x : X) : ℝ :=
  if h : x ∈ G.S then a ⟨x,h⟩ else 0

theorem sum_extend (a : ↥G.S → ℝ) (g : X → ℝ) :
    ∑ x, G.extend a x * g x = ∑ s : ↥G.S, a s * g s := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ x ∈ G.S) (fun x ↦ G.extend a x * g x)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine sum_congr (by ext; simp) fun s _ ↦ ?_
    rw [extend, dite_eq_left s.property]
  · exact sum_eq_zero fun x _ ↦ by rw [extend, dite_eq_right x.property, zero_mul]

def serviceCost (a : ↥G.S → ℝ) : ℝ :=
  ∑ s, a s * G.H.dist (G.H.leaf (G.xs G.r)) (G.H.leaf s)

/-- Uniform slope bound for rounding the service distribution. -/
theorem slope_bound {u : Updates.Point G.I} (hu : Updates.IsPoint u) (s : ↥G.S) :
    |G.slope u s| ≤ 2 * G.H.vertexDiameter := by
  have h := G.H.dist_nonneg (G.H.leaf (G.xs G.r)) (G.H.leaf s)
  unfold slope
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (div_nonneg h (by norm_num))]
  linarith only [h, G.H.dist_le_vertexDiameter (G.H.leaf (G.xs G.r)) (G.H.leaf s),
    G.H.abs_signPrice_le (GameProduct.sign_prob hu) (G.H.leaf s)]

variable (laws : SeparateLaws G.cap G.H.cell R) (f : G.H.Vertex → ℝ)
  (y : G.H.Vertex → SampleMenu.O R n k → G.H.Vertex → G.H.Vertex → ℝ)

/-- The expression tested by `Envelope.Upper`, with variable inventory. -/
def test (z : X → ℝ) : ℝ :=
  liftValue (SampleLift.tree G.D G.ω G.m laws)
    (SampleLift.state G.D G.ω k (depth k) G.xs laws G.S)
    (beta k) (delta k) (rho k) f y - (∑ x, z x * f (G.H.leaf x)) -
    (∑ r, (laws.μ r).avg (G.charge r)) -
    (Fintype.card R : ℝ) * G.B₁ * laws.E (SampleLift.base G.D G.ω G.m)

/-- The service-dependent terms use only linearity, even for signed vectors. -/
theorem payoff_eq {u : Updates.Point G.I}
    (hp : G.H.signPrice (GameProduct.sign u) = f)
    (ho : G.offset u = G.test laws f y G.z) (a : ↥G.S → ℝ) :
    Updates.payoff G.offset G.slope a u =
      G.serviceCost a / 2 + G.test laws f y (G.z - G.extend a) := by
  unfold Updates.payoff slope serviceCost test
  rw [ho, hp]
  unfold test
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, mul_add, sum_add_distrib,
    ← mul_div_assoc, ← sum_div]
  rw [G.sum_extend a (fun x ↦ f (G.H.leaf x))]
  ring

/-- Every feasible normalized test occurs at one valid point, with the encoded
count laws, the original prices and both penalties for violations exactly zero.
The same point works simultaneously for all mixed replies. -/
theorem realize (hf : PriceLip G.H.dist f) (hroot : f G.H.root = 0)
    (hy : LiftPlans (SampleLift.tree G.D G.ω G.m laws)
      (SampleLift.state G.D G.ω k (depth k) G.xs laws G.S) y) :
    ∃ (u : Updates.Point G.I) (hu : Updates.IsPoint u),
      let C := GameProduct.counts u hu
      let T₀ := SampleLift.base G.D G.ω G.m
      let A := G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs C.μ) G.S
      C = laws.encode ∧ G.H.signPrice (GameProduct.sign u) = f ∧
      C.violation T₀ = 0 ∧ FlowCoordinates.violation (C.tree T₀) A (GameProduct.flow u) = 0 ∧
      G.offset u = G.test laws f y G.z ∧
      ∀ a : ↥G.S → ℝ, Updates.payoff G.offset G.slope a u =
        G.serviceCost a / 2 + G.test laws f y (G.z - G.extend a) := by
  have hd := SampleLift.data G.D G.ω G.m k (depth k) G.xs laws G.S
  obtain ⟨b,hb,hv,_,he⟩ := FlowCoordinates.exact_of_plans hy
    (fun v hv ↦ (hd.routes v hv).cap_le)
  obtain ⟨hμ,_,ht,_,hE,hc⟩ := laws.encode_exact (SampleLift.base G.D G.ω G.m)
  let u := GameProduct.ofComponents laws.encode (G.H.signEncode f) b
  have hu : Updates.IsPoint u :=
    GameProduct.ofComponents_isPoint laws.encode (G.H.signEncode_prob hf) hb
  have hp : G.H.signPrice (GameProduct.sign u) = f := by
    funext v
    exact (G.H.signPrice_encode f v).trans (by rw [hroot, sub_zero])
  have hflow : FlowCoordinates.violation (laws.encode.tree (SampleLift.base G.D G.ω G.m))
      (SampleLift.state G.D G.ω k (depth k) G.xs laws G.S) b = 0 := by
    rw [ht]
    exact hv
  have ho : G.offset u = G.test laws f y G.z := by
    rw [G.offset_eq hu]
    change G.offsetAt laws.encode (GameProduct.sign u) b = _
    unfold offsetAt test
    dsimp only
    rw [hp, hμ, ht, hE, hc]
    unfold SampleLift.tree SampleLift.state at he hv ⊢
    rw [hv, he, zero_add, mul_zero, sub_zero]
  exact ⟨u, hu, rfl, hp, hc, hflow, ho, G.payoff_eq laws f y hp ho⟩

/-- A pointwise product bound pays for half the service cost and leaves
the remaining budget for each normalized envelope test. -/
theorem test_le_of_payoff_le {a : ↥G.S → ℝ} {p : ℝ}
    (bound : ∀ u, Updates.IsPoint u → Updates.payoff G.offset G.slope a u ≤ p)
    (hf : PriceLip G.H.dist f) (hroot : f G.H.root = 0)
    (hy : LiftPlans (SampleLift.tree G.D G.ω G.m laws)
      (SampleLift.state G.D G.ω k (depth k) G.xs laws G.S) y) :
    G.test laws f y (G.z - G.extend a) ≤ p - G.serviceCost a / 2 := by
  obtain ⟨u,hu,_,_,_,_,_,ha⟩ := G.realize laws f y hf hroot hy
  exact le_sub_iff_add_le'.mpr ((ha a).symm.trans_le (bound u hu))

end OnlineMetricMatching.PathAllocation.SampleGame.Data
