module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.FlowCoordinatesRepair

/-!
# Repairing a product point at its own price

`SampleGame.Data.repair` produces one feasible test for the envelope. Count repair
preserves the margins for flow repair. The violation penalty pays the linear count
loss and the square-root flow loss separately, without an upper bound on either.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame.Data

open SampleTree (depth)
open SampleMenu (O)
open SampleParameters (beta delta rho Bounds)
open SampleLift (tree state base)
open scoped Classical

private theorem pay_repairs {t B a c s τ E E' v v' p q : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (hB : 3 * t + a ^ 2 / τ ≤ B)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (he : |E - E'| ≤ 3 * c)
    (hv : v - v' ≤ a * Real.sqrt s) :
    v - p - q - t * E - B * (c + s) ≤ v' - p - q - t * E' + τ := by
  have hsq := two_mul_le_add_mul_sq (a := 1) (b := a * Real.sqrt s) hτ
  rw [one_pow, mul_one, mul_pow, Real.sq_sqrt hs, ← mul_assoc τ⁻¹, ← div_eq_inv_mul] at hsq
  have hnn : 0 ≤ a ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
  have hcount : 3 * t ≤ B := (le_add_of_nonneg_right hnn).trans hB
  have hflow : a ^ 2 / τ ≤ B := (le_add_of_nonneg_left (by positivity)).trans hB
  linarith only [hv, hsq, hτ, mul_nonneg hnn hs,
    mul_le_mul_of_nonneg_right hcount hc, mul_le_mul_of_nonneg_right hflow hs,
    mul_le_mul_of_nonneg_left (abs_le.mp he).1 ht]

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
    {n k : ℕ} (G : SampleGame.Data X R n k)

/-- At a valid product point, keep the price, common laws and count tree.
The returned plans are feasible on the original support. The coefficient
bounds are required only at the input point's margins. -/
theorem repair {u : Updates.Point G.I} (hu : Updates.IsPoint u)
    (hr : Fintype.card R ≤ ∑ x, G.cap x) (hm : ∑ x, G.cap x ≤ G.m)
    (hk : Bounds k) {P τ : ℝ}
    (hb : let C := GameProduct.counts u hu
          FlowCoordinates.Bounds (C.tree (base G.D G.ω G.m))
            (G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs C.μ) G.S)
            (beta k) (delta k) (rho k) P)
    (h₁ : 0 ≤ G.B₁) (hτ : 0 < τ)
    (h₂ : 3 * Fintype.card R * G.B₁ +
      (FlowCoordinates.factor G.H.Vertex (O R n k) (G.H.Vertex ⊕ X) P) ^ 2 / τ ≤ G.B₂) :
    let C := GameProduct.counts u hu
    let T₀ := base G.D G.ω G.m
    let f := G.H.signPrice (GameProduct.sign u)
    PriceLip G.H.dist f ∧
    ∃ L : SeparateLaws G.cap G.H.cell R,
      L.μ = C.μ ∧ L.tails = C.tails ∧ L.tree T₀ = C.tree T₀ ∧
      ∃ y, LiftPlans (tree G.D G.ω G.m L) (state G.D G.ω k (depth k) G.xs L G.S) y ∧
        G.offset u ≤ liftValue (tree G.D G.ω G.m L) (state G.D G.ω k (depth k) G.xs L G.S)
          (beta k) (delta k) (rho k) f y - (∑ x, G.z x * f (G.H.leaf x)) -
          (∑ r, (L.μ r).avg (G.charge r)) - (Fintype.card R : ℝ) * G.B₁ * L.E T₀ + τ := by
  intro C T₀ f
  have hf : PriceLip G.H.dist f := G.H.signPrice_lip (GameProduct.sign_prob hu)
  obtain ⟨L, hμ, htails, hT, he⟩ := C.repair T₀
  refine ⟨hf, L, hμ, htails, hT, ?_⟩
  let T := tree G.D G.ω G.m L
  let A := state G.D G.ω k (depth k) G.xs L G.S
  have hd := SampleLift.data G.D G.ω G.m k (depth k) G.xs L G.S
  have margins : FlowCoordinates.Margins T A := by
    refine ⟨?_, fun v hv ↦ (hd.routes v hv).cap_le, ?_⟩
    · intro v hv o
      have h : G.H.ht v < n+1 := G.H.mem_edges.mp hv
      exact (L.supply_nn (SampleMenu.offers G.D G.ω k (depth k) G.xs v h) o).trans
        (SampleMenu.supply_eq G.D G.ω k (depth k) G.xs v h L.μ o).symm.le
    · intro v
      change 0 ≤ (L.tree T₀).mean v
      rw [hT]
      exact (C.mean_mem T₀ hr hm v).1
  have bounds : FlowCoordinates.Bounds T A (beta k) (delta k) (rho k) P := by
    change FlowCoordinates.Bounds (L.tree T₀)
      (G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs L.μ) G.S)
      (beta k) (delta k) (rho k) P
    rw [hT, hμ]
    exact hb
  obtain ⟨z, hz, _, hv⟩ := FlowCoordinates.repair_value (GameProduct.flow_point hu)
    margins bounds (f := f) (fun _ hv ↦ hd.fits hf hv)
  obtain ⟨y, hy⟩ := SampleLift.best G.D G.ω G.m k (depth k) G.xs L G.S (delta k) f
  refine ⟨y, hy.plans, ?_⟩
  have loss := (sub_le_sub_left (SampleLift.le_best hk.lift hz hy) _).trans (abs_le.mp hv).2
  rw [G.offset_eq hu]
  unfold offsetAt
  dsimp only
  rw [← hT, ← hμ]
  rw [mul_assoc 3] at h₂
  exact pay_repairs (mul_nonneg (Nat.cast_nonneg _) h₁) hτ h₂ (C.violation_nonneg T₀)
    (FlowCoordinates.violation_nonneg T A (GameProduct.flow u)) he loss

end OnlineMetricMatching.PathAllocation.SampleGame.Data
