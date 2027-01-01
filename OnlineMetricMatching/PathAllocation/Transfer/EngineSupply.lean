module

public import OnlineMetricMatching.PathAllocation.Service.SampleEngineStep
public import OnlineMetricMatching.PathAllocation.Service.SamplePrimitive
public import OnlineMetricMatching.PathAllocation.Transfer.CostBridge

/-!
# From a service engine to the matching bound

`comparisons` certifies the actual chronological trace of the engine. The rule in
`primitive` uses the given site and label numberings on every seed. For the cost
bound alone, `supply` instantiates an engine at the component's own scan order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EngineSupply

open SampleService (Engine)

/-- A common coefficient for the online marker and the two service calls. -/
def constant : ℝ := max 4 SamplePrimitive.constant

theorem four_le_constant : 4 ≤ constant := le_max_left _ _

section Component

variable {X S : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype S] {k : ℕ}
    (E : Engine X k) (D : SiteMetric X) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (sites : Fin (Fintype.card X) ≃ X) (hk : 1 ≤ k)

/-- Use the same site enumeration for the engine's fallback and the transport scan. -/
def games (ω : Tape X (topLevel k + 1)) : BatchedGame X (X × ℝ) (k^24) (k^8) :=
  letI : ScanOrder X := ⟨_, sites.symm⟩
  E.batched D ω v hk

variable [DecidableEq X] (hd : ∀ a b, dist a b = (D.dist a b : ℝ))
    (hb : ∀ a b, D.dist a b ≤ k^2) (bounds : SampleParameters.Bounds k)
    (hs : Fintype.card S ≤ k) (hv : Function.Surjective v)

include hd hb bounds hs hv in
/-- The terminal test uses the rounded charge of each chronological destination.
The continuation past the last arrival never enters the comparison. -/
theorem comparisons :
    SamplePrimitive.Comparisons D v sites (games E D v sites hk) := by
  let : ScanOrder X := ⟨_, sites.symm⟩
  intro ω u hu b hi
  have hx := (Fintype.card_le_of_surjective v hv).trans hs
  let c := fun i : ℕ ↦ ChargeGrid.charge D ω k (SampleTree.depth k) (u i).1 (u i).2
  let y := Function.extend Fin.val (v ∘ b) (Prod.fst ∘ u)
  have hy (i : Fin (Fintype.card S)) : y i.val = v (b i) :=
    Fin.val_injective.extend_apply (v ∘ b) (Prod.fst ∘ u) i
  obtain ⟨hn, hpos, hz, hsym, htri, _, hdiam⟩ := SampleTree.geometry D hk hb ω
  have geom : Transport.Geometry (SampleTrajectory.leafDist D ω) (64 / 3 * (k : ℝ)^2) :=
    ⟨hpos, hz, hsym, htri, hdiam, hn⟩
  have step := E.oneStep D ω v hk hd hb bounds hs hx u hu
  obtain ⟨p, pooled, comp⟩ := SampleTrajectory.comparison D ω v u c _
    (E.batched D ω v hk) bounds geom step b hi y hy
  refine ⟨fun _ ↦ 100 / (k : ℝ)^16, p, pooled, fun i ↦ c i (y i), comp,
    fun _ _ ↦ le_rfl, ?_⟩
  intro i
  change c i.val (y i.val) ≤ _
  rw [hy]
  have mark := hu i.val i.isLt
  exact (ChargeGrid.charge_bounds D ω (SampleTree.depth k) hd hb hk hx
    (u i.val).1 (v (b i)) mark.1 mark.2).2.1

variable [DecidableEq S]

/-- The service on a uniform seed, with both numberings fixed by the caller. -/
def rule : TapePolicy.Seed X k → Rule (X × ℝ) S :=
  SamplePrimitive.rule D v f sites (games E D v sites hk)

include hd hb bounds hs hv in
/-- Cost of this very rule on a normalized integer component. -/
theorem primitive :
    TwoPass.Primitive k 12 constant v (TapePolicy.ideal hk (rule E D v f sites hk)) :=
  SamplePrimitive.mono v
    (SamplePrimitive.primitive D v f sites (games E D v sites hk) hd hb hk hs
      (comparisons E D v sites hk hd hb bounds hs hv) hv)
    (le_max_right _ _)

end Component

/-- An engine is supplied for each positive size and each caller's scan order. -/
def Engines : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (X : Type) [Fintype X] [Nonempty X] [MetricSpace X]
    [ScanOrder X], Nonempty (Engine X k)

/-- The parameter bounds come from the cost reduction, with no additional cutoff. -/
theorem supply (engines : Engines) : CostBridge.Supply constant 0 := by
  classical
  intro k hk _ bounds X _ _ _ S _ v hv _ hs f sites D hd hb
  let : ScanOrder X := ⟨_, sites.symm⟩
  obtain ⟨E⟩ := engines k hk X
  exact ⟨rule E D v f sites hk, primitive E D v f sites hk hd hb bounds hs hv⟩

/-- The service guarantee alone suffices for the finite lottery cost bound. -/
theorem matchingBound (engines : Engines) : MatchingBound :=
  CostBridge.matchingBound four_le_constant (supply engines)

end OnlineMetricMatching.PathAllocation.EngineSupply
