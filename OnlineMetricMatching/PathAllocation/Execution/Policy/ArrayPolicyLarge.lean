module

public import OnlineMetricMatching.PathAllocation.Cost
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.SeedOrder
public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysOutput

/-!
# The virtual command interface

The input describes the original component. Both engine and marker use the
rounded metric on the same type. The supplied copy numbering fixes the site
order for the solver, the transport scan and the ranks on both tape draws.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPolicy

open LocalArrays TwoPass TapePolicy
open scoped Classical

section Component

variable {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
    {k : ℕ} (hk : 1 ≤ k) (v : S → X) (hv : Function.Surjective v)
    (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X)

/-- The engine sees the enumeration by first copy, also used to relabel the seed. -/
def sigma : Seed X k → Rule (X × ℝ) S :=
  let sites := ArraySites.enum f hv
  letI : MetricSpace X := rounded X hk
  letI : ScanOrder X := ⟨_, sites.symm⟩
  EngineSupply.rule (ConcreteEngine.engine X hk) D v f sites hk ∘ SeedOrder.seed sites

/-- The marker uses the copy order even when distinct copies coincide. -/
def marker : Marker X S :=
  @onlineMarker X S (rounded X hk) _ _ k v f

/-- Both estimates hold for the exact choices in the command interface. -/
theorem estimates (g : Geometry X k) (bounds : SampleParameters.Bounds k)
    (hm : 1 ≤ Fintype.card S) (hs : Fintype.card S ≤ k)
    (hd : ∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) :
    Estimates hk 12 EngineSupply.constant v (sigma hk v hv f D) (marker hk v f) := by
  let sites := ArraySites.enum f hv
  apply SeedOrder.estimates_seed sites
  apply CostBridge.rounded_estimates hk g EngineSupply.four_le_constant v f hm hs
  let : MetricSpace X := rounded X hk
  let : ScanOrder X := ⟨_, sites.symm⟩
  exact EngineSupply.primitive (ConcreteEngine.engine X hk) D v f sites hk hd hb bounds hs hv

omit [Nonempty X] in
/-- Recover the array lookup interface directly from the inputs of `Large`. -/
theorem context {T n b : ℕ} {ω : RunningTime.Tape T} {x : Fin n → X} {u : Input}
    (hs : Fintype.card S ≤ k) (g : Geometry X k)
    (hd : ∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ))
    (hn : n ≤ Fintype.card S) (d : u.Describes v f k ω x) (hb : ArraySites.budget k ≤ b) :
    ArrayMetric.Context u b v f x (ArraySites.enum f hv) D := by
  have size := d.size
  subst k
  exact ArrayMetric.context hk g hb ⟨d.copies, d.copies.trans_le hs, d.metric⟩ hv d.rows hn
    d.requests (fun x y ↦ (hd x y).symm)

end Component

/-- A single virtual command must work from arbitrary scratch on every prefix.
Only the odd transcript is required. The enclosing program handles the cutoff,
local repair, packing, and the clock for the compiled command. -/
def Large (cmd : Stmt) (budget : ℕ → ℕ) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T), SampleParameters.Bounds k →
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
      (v : S → X) (hv : Function.Surjective v), 1 ≤ Fintype.card S →
      ∀ (hs : Fintype.card S ≤ k), Geometry X k →
      ∀ (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X),
        (∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k^2) →
        ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
          (u : Input), u.Describes v f k ω x → ∀ (a : Mem) (b : ℕ), budget k ≤ b →
          cmd.Safe u b a ∧ ∀ i : Fin n, (cmd.run u a).nat (2*(8+i.rev.val)+1) =
            (f ((virtualRule hk ((Fintype.card_le_of_surjective v hv).trans hs) ht
              (ArraySites.enum f hv) (sigma hk v hv f D) (marker hk v f) ω).run x hn i)).val

end OnlineMetricMatching.PathAllocation.ArrayPolicy
