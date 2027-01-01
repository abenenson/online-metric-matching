module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommandsPolicy
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitDriver
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitPolicyAudit
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitResponse
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitScale

/-!
# From a checked array policy to bounded driver histories

`BitDriver.family_of_implementation` fixes the replay rules before any request.
`ArrayPolicy.driverHistory_clean` uses one polynomial height for all calls on all prefixes.
`ArrayPolicy.bitProgramBound_clean` combines these histories with the cost and time guarantees.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays RunningTime RunningTime.RAM RunningTime.Doubling
open scoped Classical

/-- A fixed word determines the component rules simultaneously for every request port. -/
theorem BitDriver.family_of_implementation {N : ℕ} {C : ℝ} {policy : Cmd} {clock : ℕ → ℕ}
    (h : TapePolicy.Implementation N 12 C policy clock) : BitDriver.Family policy clock := by
  intro Y _ _ k T v hk ht w
  let _ := Fintype.ofFinite (Set.range v)
  have hv : Function.Surjective (sites v) := Set.rangeFactorization_surjective (f := v)
  choose G he using FairTape.cell h hk ht hv
  let F (u : Fin T → Fin 2) : Doubling.Family (sites v) := fun b c ↦ G b c u
  exact ⟨F (FairTape.pack (FairTape.embed w)), fun y b hb c ↦
    he b c (request v (FairTape.embed w) y) hb⟩

namespace ArrayPolicy

variable {c : Stmt} {B A : ℕ → ℕ} {d : ℕ}

/-- The array checks suffice for every successful history of the cleaned command.
The response starts after receipt and uses the phase of the extended projected prefix. -/
theorem driverHistory_clean (large : Large c B) (hB : Poly B) (hA : Poly A)
    (checks : GoodChecks (fun k ↦ Heights.tables (A k)) c B) (regular : Regular c)
    (depth : ∀ k, 1 ≤ k → budget B k < (k+1)^d) :
    ∃ W, Poly W ∧ DriverHistory (cleanPolicy c d) W := by
  obtain ⟨W, poly, width, audit⟩ := cleanPolicy_audit large hB hA checks
    (regular_command regular) depth (fun L _ _ ↦ checked_ordered (Watch.basic_tables L))
    (fun L _ _ ↦ ArrayFinalLabels.checked_cmd (Watch.basic_tables L))
  have family := BitDriver.family_of_implementation (implementation_clean large d)
  refine ⟨W, poly, BitDriver.driverHistory width family ?_⟩
  intro Y _ _ k T v hk ht w f b n x y hn p L hp q g phase s hs
  have hv : Function.Surjective (sites v) := Set.rangeFactorization_surjective (f := v)
  have ha := audit k T p b q g hk ht (sites v) hv
  exact (BitResponse.respond_spec (C := g.spec) v hk f y (fun _ _ ↦ rfl) rfl hp x hn
    _ hs.receive rfl ha (g.scaleOK phase)).2

/-- The large array program, its table checks and a fixed sweep depth give the full
real-tape and fair-word bound, including the polynomial height of each transcript. -/
theorem bitProgramBound_clean (large : Large c B) (hB : Poly B) (hA : Poly A)
    (checks : GoodChecks (fun k ↦ Heights.tables (A k)) c B) (regular : Regular c)
    (depth : ∀ k, 1 ≤ k → budget B k < (k+1)^d) : BitProgramBound := by
  obtain ⟨W, poly, hist⟩ := driverHistory_clean large hB hA checks regular depth
  exact bitProgramBound_of_driverHistory (cleanClock_poly c d hB)
    ((by norm_num : (0 : ℝ) ≤ 4).trans EngineSupply.four_le_constant)
    (implementation_clean large d) poly hist

end ArrayPolicy

end OnlineMetricMatching.PathAllocation
