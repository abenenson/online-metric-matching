module

public import OnlineMetricMatching.PathAllocation.Service.EnvelopeReply
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.ProductRepair
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.SampleRouteBounds

/-! A pointwise pure service bound for the penalized product game. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame.Data

open SampleTree (depth)
open SampleMenu (O)
open scoped Classical

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t k : ℕ}
    (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)

/-- Every product point admits a pure reply. Repair and deletion each cost at most `τ`,
and the price used by the service term is unchanged by repair. -/
theorem witness (hlast : G.r = Fin.last t) (mark : ℝ) {old τ : ℝ}
    (prior : Envelope.Upper G.D G.ω G.m k G.cap (G.xs ∘ Fin.castSucc)
      (G.charge ∘ Fin.castSucc) G.B₁ G.S G.z old)
    (hd : ∀ x y, dist x y = (G.D.dist x y : ℝ)) (hb : ∀ x y, G.D.dist x y ≤ k^2)
    (hk : SampleParameters.Bounds k) (hcard : Fintype.card X ≤ k)
    (hcap : t+1 ≤ ∑ x, G.cap x) (hm : ∑ x, G.cap x ≤ G.m) (hr : t+1 ≤ k^10)
    (ha : 1 / (k : ℝ) ≤ mark) (hS : G.S.Nonempty) (hz : ∀ x ∉ G.S, G.z x = 0)
    (hτ : 0 < τ) (hB : 0 ≤ G.B₁)
    (h₁ : Envelope.replyFactor (Fin (t+1)) G.D k G.ω +
      (Envelope.replyRate G.D k G.ω)^2 / τ ≤ G.B₁)
    (h₂ : 3 * Fintype.card (Fin (t+1)) * G.B₁ +
      (FlowCoordinates.factor G.H.Vertex (O (Fin (t+1)) (topLevel k) k)
        (G.H.Vertex ⊕ X) (SampleRouteBounds.u k)) ^ 2 / τ ≤ G.B₂)
    (hc : ∀ x, SampleRow.charge G.D G.ω k (depth k) (G.xs (Fin.last t)) mark x ≤
      G.charge (Fin.last t) x) :
    ∀ u : Updates.Point G.I, Updates.IsPoint u → ∃ s : ↥G.S,
      G.offset u + G.slope u s ≤ old + 2 * τ := by
  intro u hu
  let C := GameProduct.counts u hu
  have bounds := SampleRouteBounds.flow_bounds_of_edges G.D G.ω G.xs C.μ G.S hk
    (C.tree (SampleLift.base G.D G.ω G.m)) rfl
  obtain ⟨hf, L, _, _, _, y, hy, hoff⟩ :=
    G.repair hu (by rwa [Fintype.card_fin]) hm hk bounds hB hτ h₂
  obtain ⟨s, hs⟩ := Envelope.Upper.reply_last (xs := G.xs) (charge := G.charge) mark prior
    hd hb hk hcard hm hr ha hS hz hτ hB h₁ hc L (G.H.signPrice (GameProduct.sign u)) y hf hy
  refine ⟨s, ?_⟩
  rw [Fintype.card_fin, Nat.cast_add_one] at hoff
  rw [slope, hlast, two_mul, ← add_assoc old τ τ]
  refine (add_le_add hoff le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add hs le_rfl

end OnlineMetricMatching.PathAllocation.SampleGame.Data
