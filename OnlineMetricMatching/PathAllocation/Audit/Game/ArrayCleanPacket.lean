module

public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanFlowPacket
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanGradient
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanMatrix
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanPass
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanTree
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayTableBound

/-!
# One table policy for the two service passes

`packetClean` checks all three branches at an arbitrary atom key. This supplies
the solver expressions for both runs. The resulting `regular` and `goodChecks`
cover the auxiliary pass, the marker built from its answers and the main pass.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCleanPacket

open LocalArrays
open ArraySolverProgram (solve)

/-- The cuts use padded table sizes. Each right branch subtracts its own cut
before reading the next table, even when the key is unoccupied. -/
theorem packetClean {s : ℕ} : ArrayCleanGradient.PacketClean ArrayPacket.packet s := by
  intro Γ _ E y key h hy hk
  have edges := h.run.support_edges
  have tree := (Clean.atomTree edges h.rows Clean.siteCount Clean.gameInput_m).size
  have matrix := (Clean.atomMatrix edges (counts := ArrayCounts.counts E.run E.rows)
    (fun hj ↦ Clean.counts_counts h.run h.rows hj) h.rows Clean.siteCount Clean.gameInput_m).size
  have hj := hk.sub tree
  unfold ArrayPacket.packet
  exact .ifLE tree hk
    (.ifLE matrix hj (Clean.flowPacket_packet h (hj.sub matrix)) (Clean.matrix_packet h hj))
    (Clean.tree_packet h hy hk)

/-- The atom sum uses the same reader in the mixed, probe and uniform modes. -/
theorem fields (run : Fin 2) : ArrayCleanSolver.Fields run :=
  ArrayCleanGradient.fields packetClean run

/-- All solver tests pass at the height for the original input size. -/
theorem tests (u : Input) (run : Fin 2) :
    ArraySolverProgram.Tests (ArrayTableBound.Q u.k) u run :=
  ArrayCleanSolver.tests (fields run) (ArrayTableBound.basic u.k) u

/-- The weight bound includes the last iteration and the one used at padding cells. -/
theorem solved : ArrayBatch.Solves ArrayTableBound.Q solve ArraySolverProgram.cost :=
  ArraySolverProgram.checked ArrayTableBound.basic tests ArrayTableBound.one ArrayTableBound.weights

/-- Regularity of both passes and the intervening marker. -/
theorem regular :
    Regular (ArrayPassSpec.command (ArrayChronology.pass solve)) :=
  ArrayChronology.command_regular (fun run ↦ ArrayCleanSolver.regular (fields run))

/-- The original solver cost suffices in the chronological pass budget. -/
theorem budget_poly : RunningTime.RAM.Poly
    (ArrayPassSpec.budget (ArrayPassData.budget
      (ArrayChronology.budget ArraySolverProgram.cost))) :=
  ArrayPassSpec.budget_poly (ArrayPassData.budget_poly
    (ArrayChronology.budget_poly ArraySolverProgram.cost_poly))

/-- The marker uses the height already checked for both solvers. -/
theorem goodChecks :
    ArrayPolicy.GoodChecks ArrayTableBound.Q
      (ArrayPassSpec.command (ArrayChronology.pass solve))
      (ArrayPassSpec.budget (ArrayPassData.budget
        (ArrayChronology.budget ArraySolverProgram.cost))) :=
  ArrayChronology.goodChecks ArrayTableBound.basic solved
    (ArrayTableBound.marker fun u ↦ ArrayMarkAudit.static_of_basic (ArrayTableBound.basic u.k) u)

end OnlineMetricMatching.PathAllocation.ArrayCleanPacket
