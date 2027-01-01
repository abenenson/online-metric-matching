module

public import OnlineMetricMatching.PathAllocation.Service.EnvelopeData
public import OnlineMetricMatching.PathAllocation.Service.Transport.Transport

/-! Shrinking the support, normalizing prices and pooling virtual inventory. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Envelope

open SampleTree (H depth)
open SampleMenu (O)
open SampleParameters (beta delta rho)
open SampleLift (tree state base)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n : ℕ} {D : SiteMetric X} {ω : Tape X (n+1)} {m k : ℕ} {cap : X → ℕ}
  {xs : R → X} {charge : R → X → ℝ} {B₁ : ℝ} {S : Finset X} {z : X → ℝ} {p : ℝ}

theorem Upper.mono (h : Upper D ω m k cap xs charge B₁ S z p) {q : ℝ} (hp : p ≤ q) :
    Upper D ω m k cap xs charge B₁ S z q :=
  fun laws f y hf hy ↦ (h laws f y hf hy).trans hp

theorem Upper.mono_charge (h : Upper D ω m k cap xs charge B₁ S z p)
    {c : R → X → ℝ} (hc : ∀ r x, charge r x ≤ c r x) :
    Upper D ω m k cap xs c B₁ S z p := by
  intro laws f y hf hy
  exact le_trans (sub_le_sub (sub_le_sub le_rfl
    (Finset.sum_le_sum fun r _ ↦ (laws.μ r).mono (hc r))) le_rfl) (h laws f y hf hy)

/-- Even the empty support is allowed. Only the larger support needs reoptimization. -/
theorem Upper.shrink (h : Upper D ω m k cap xs charge B₁ S z p)
    (hb : LiftBudget (beta k) (delta k) (rho k) (depth k)) {S' : Finset X} (hs : S' ⊆ S) :
    Upper D ω m k cap xs charge B₁ S' z p := by
  intro laws f y hf hy
  obtain ⟨_, w, hw, hle⟩ := SampleLift.shrink D ω m k (depth k) xs laws hs hb hf
  exact le_trans (sub_le_sub (sub_le_sub
    (sub_le_sub (hle y hy) le_rfl) le_rfl) le_rfl) (h laws f w hf hw.plans)

/-- With the correct total inventory it suffices to test prices vanishing at the root. -/
theorem upper_iff_normalized
    (hz : ∑ x, z x = (↑(∑ x, cap x) : ℝ) - Fintype.card R) :
    Upper D ω m k cap xs charge B₁ S z p ↔
    ∀ (laws : SeparateLaws cap (H D ω).cell R) (f : (H D ω).Vertex → ℝ)
      (y : (H D ω).Vertex → O R n k → (H D ω).Vertex → (H D ω).Vertex → ℝ),
      PriceLip (H D ω).dist f → f (H D ω).root = 0 →
      LiftPlans (tree D ω m laws) (state D ω k (depth k) xs laws S) y →
      liftValue (tree D ω m laws) (state D ω k (depth k) xs laws S)
        (beta k) (delta k) (rho k) f y - (∑ x, z x * f ((H D ω).leaf x)) -
        (∑ r, (laws.μ r).avg (charge r)) -
        (Fintype.card R : ℝ) * B₁ * laws.E (base D ω m) ≤ p := by
  refine ⟨fun h laws f y hf _ ↦ h laws f y hf, ?_⟩
  intro h laws f y hf hy
  let c := -f (H D ω).root
  have hl : PriceLip (H D ω).dist (fun v ↦ f v + c) := by
    intro v w
    rw [add_sub_add_right_eq_sub]
    exact hf v w
  have hu := h laws _ y hl (add_neg_cancel _) hy
  have hm : ∑ x, z x = (tree D ω m laws).mass := hz
  rw [liftValue_shift] at hu
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm,
    add_sub_add_right_eq_sub] at hu
  exact hu

open Transport

/-- The change in the leaf pairing costs at most the movement of the pooled rows. -/
theorem Upper.pool [DecidableEq X] {G : ℕ} {T : Plan X} {b : X}
    (h : Upper D ω m k cap xs charge B₁ (live T) (fraction G (row T)) p)
    (hb : LiftBudget (beta k) (delta k) (rho k) (depth k)) (ht : Target G T b) :
    Upper D ω m k cap xs charge B₁ (live (Transport.pool G T b))
      (fraction G (row (Transport.pool G T b)))
      (p + movement (fun i j ↦ (H D ω).dist ((H D ω).leaf i) ((H D ω).leaf j)) G T b) := by
  intro laws f y hf hy
  have hu := h.shrink hb (pool_live ht) laws f y hf hy
  let g := fun i ↦ f ((H D ω).leaf i)
  have hc := price_change (G := G) (T := T) (b := b) g
    (fun i j ↦ hf ((H D ω).leaf i) ((H D ω).leaf j))
  have hv (a : X → ℕ) : value G a g = ∑ i, fraction G a i * f ((H D ω).leaf i) := by
    simp only [value, fraction, g, div_eq_mul_inv, Finset.sum_mul, mul_right_comm _ (G : ℝ)⁻¹]
  rw [hv, hv] at hc
  linarith only [hu, hc]

end OnlineMetricMatching.PathAllocation.Envelope
