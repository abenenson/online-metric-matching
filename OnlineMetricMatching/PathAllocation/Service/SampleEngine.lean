module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRow
public import OnlineMetricMatching.PathAllocation.Service.Transport.Transport

/-! A service consumes only the current prefix. Its legality is independent of
the price bound, the marks and the numerical regime of the comparison. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleService

open scoped Classical

/-- A service in ticks. The old bound and mark are proof inputs only.
The bound after service still tests the full pre-service support. -/
structure Engine (X : Type) [Fintype X] [Nonempty X] [MetricSpace X] (k : ℕ) where
  run : ∀ {t : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k),
    G.S.Nonempty → (t+1 ≤ ∑ x, G.cap x) → X → ℕ
  legal : ∀ {t : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k) hS hcap,
    (∑ x, run G hS hcap x) = k^24 ∧ ∀ x, 0 < run G hS hcap x → x ∈ G.S
  upper : ∀ {t : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k) hS hcap
      (p mark : ℝ),
    (∀ a b, dist a b = (G.D.dist a b : ℝ)) →
    (∀ a b, G.D.dist a b ≤ k^2) →
    1 ≤ k → SampleParameters.Bounds k → Fintype.card X ≤ k →
    G.r = Fin.last t → (∑ x, G.cap x) ≤ G.m → G.m ≤ k^10 →
    G.B₁ = ((k : ℝ)+1)^(100*14) → G.B₂ = ((k : ℝ)+1)^(100*30) →
    1 / (k : ℝ) ≤ mark →
    (∀ r x, |G.charge r x| ≤ ((k : ℝ)+1)^200) →
    (∀ y, SampleRow.charge G.D G.ω k (SampleTree.depth k) (G.xs G.r) mark y ≤
      G.charge G.r y) →
    (∀ x, 0 ≤ G.z x) → (∀ x ∉ G.S, G.z x = 0) →
    (∑ x, G.z x) = (↑(∑ x, G.cap x) : ℝ) - Fintype.card (Fin (t+1)) + 1 →
    Envelope.Upper G.D G.ω G.m k G.cap (fun i : Fin t ↦ G.xs i.castSucc)
      (fun i ↦ G.charge i.castSucc) G.B₁ G.S G.z p →
    Envelope.Upper G.D G.ω G.m k G.cap G.xs G.charge G.B₁ G.S
      (G.z - Transport.fraction (k^24) (run G hS hcap))
      (p + 100 / (k : ℝ)^16 -
        Transport.cost (fun x y ↦ G.H.dist (G.H.leaf x) (G.H.leaf y))
          (k^24) (G.xs G.r) (run G hS hcap) / 2)

end OnlineMetricMatching.PathAllocation.SampleService
