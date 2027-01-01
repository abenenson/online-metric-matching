module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayChronologyPass
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanEnsembleTicks
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanLabels
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanMark
public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayCleanPolicy
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanPool
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassSpecCompose

/-!
# Scalar checks for both chronological passes

`ArrayRowCycle.static_of_basic` covers all fixed commands around the solver.
`ArrayChronology.pass_regular` transports the solver's write bound, while
`ArrayChronology.passes_of_basic` uses its execution contract at the original budget.
Only `ArrayChronology.goodChecks` needs checks for the marker between passes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays

variable {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}

namespace ArrayRowCycle

open CleanCmd

/-- Start the transport plan, clear the ensemble and install the identity label map. -/
theorem clean_init : CleanCmd init :=
  planStart.seq (ensembleZero.seq labelInit)

/-- Choose the tape for this pass. -/
theorem clean_run (run : Fin 2) : CleanCmd ((Expr.lit run.val).assign 4 1) :=
  assign (Clean.lit run.val) 1

/-- Read the persistent row choice from that tape. -/
theorem clean_row (run : Fin 2) : CleanCmd ((rowExpr run).assign 4 2) :=
  assign (Clean.lit run.val).draw_ensemble 2

/-- Resolve the current request to a site using the traversal counter. -/
theorem clean_site : CleanCmd (siteExpr.assign 4 3) :=
  assign (Clean.scalar (by decide : 0 < 4)).request.siteIndex 3

/-- These three assignments share the same scratch frontier. -/
theorem clean_header (run : Fin 2) : CleanCmd (header run) :=
  (clean_run run).seq ((clean_row run).seq clean_site)

/-- Set up the selected row, serve the batch and recover the physical label. -/
theorem clean_selected : CleanCmd ArraySelected.command :=
  frameSetup.seq (ensembleCommand.seq labelCommand)

/-- Each fixed command passes the checks starting from arbitrary memory. -/
theorem static_of_basic (basic : ∀ k, Watch.Basic (Q k)) (u : Input) (run : Fin 2) :
    Static Q u run where
  basic := basic u.k
  start _ := clean_init.checked (basic u.k)
  reset := ArrayBatch.resetCheck (basic u.k)
  count := ArrayBatch.countCheck (basic u.k)
  prepare := ArrayBatch.prepCheck (basic u.k)
  finish := ArrayBatch.finishCheck (basic u.k)
  pass _ := (clean_run run).checked (basic u.k)
  row _ := (clean_row run).checked (basic u.k)
  site _ := clean_site.checked (basic u.k)
  selected _ := clean_selected.checked (basic u.k)

/-- A row needs the write bound for just the solver selected by the run. -/
theorem cycle_regular {run : Fin 2} (hs : Regular (solve run)) :
    Regular (cycle solve run) :=
  (ArrayBatch.batch_regular hs).seq ((clean_header run).regular.seq clean_selected.regular)

end ArrayRowCycle

namespace ArrayChronology

/-- Both the answer and the time index are held below scratch slot four. -/
theorem storeAnswer_regular : Regular storeAnswer :=
  (CleanCmd.store (Clean.scalar (by decide : 2 < 4))
    ((Clean.lit 8).add (Clean.scalar (by decide : 0 < 4)))).regular

/-- The prefix length, row cycle and answer store use the same traversal bound. -/
theorem pass_regular (solve_regular : ∀ run, Regular (solve run)) (run : Fin 2) :
    Regular (pass solve run) :=
  ArrayRowCycle.clean_init.regular.seq (Regular.traverse (Clean.n (s := 4)).tame 0
    ((ArrayRowCycle.cycle_regular (solve_regular run)).seq storeAnswer_regular))

/-- Basic scalar checks suffice outside the solver, for either draw and every prefix. -/
theorem passes_of_basic (basic : ∀ k, Watch.Basic (Q k))
    (solved : ArrayBatch.Solves Q solve cost) :
    ArrayPassSpec.Passes Q (pass solve) (ArrayPassData.budget (budget cost)) :=
  passes solved (ArrayRowCycle.static_of_basic basic)

/-- The marker and both passes preserve regularity independently of the check policy. -/
theorem command_regular (solve_regular : ∀ run, Regular (solve run)) :
    Regular (ArrayPassSpec.command (pass solve)) :=
  (pass_regular solve_regular 0).seq
    (ArrayMarkProgram.program_regular.seq (pass_regular solve_regular 1))

/-- The marker checks apply to the labels produced by the auxiliary pass. -/
theorem goodChecks (basic : ∀ k, Watch.Basic (Q k)) (solved : ArrayBatch.Solves Q solve cost)
    (marker : ArrayPassSpec.MarkerOK Q) :
    ArrayPolicy.GoodChecks Q (ArrayPassSpec.command (pass solve))
      (ArrayPassSpec.budget (ArrayPassData.budget (budget cost))) :=
  ArrayPassSpec.checks (passes_of_basic basic solved) marker

end ArrayChronology
end OnlineMetricMatching.PathAllocation
