module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanEnsembleScans
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTransfer
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTicks

/-!
# Clean ensemble transfers and requests

`CleanCmd.ensembleTransfer` covers the initial repair, both descents and
the final move, including the branch for coincident sites.
`CleanCmd.ensembleCommand` composes insertion with the residual demand loop.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

private theorem endpoint_lt {s : ℕ} (high : Bool) (hs : 9 < s) :
    (if high then 3 else 9) < s := by
  split <;> omega

namespace Clean

variable {s : ℕ}

/-- The separating height depends on the run and the two endpoint slots. -/
theorem ensembleHeight (hs : 9 < s) : Clean s ArrayEnsembleTransfer.height :=
  ensembleSplit (rowReg (by omega)) (rowReg (by omega)) (rowReg hs)

/-- Select the initial row for the appropriate endpoint. -/
theorem ensembleFirstRow (high : Bool) (hs : 10 < s) :
    Clean s (ArrayEnsembleTransfer.firstRow high) :=
  ensembleInitial high (rowReg (by omega)) (rowReg (by omega)) ensembleRows (rowReg hs)
    (rowReg (endpoint_lt high (by omega)))

/-- Compare the two saved rows. -/
theorem ensembleTrigger (hs : 16 < s) : Clean s ArrayEnsembleTransfer.trigger :=
  ensembleStartTest (rowReg (by omega)) (rowReg (by omega)) (rowReg (by omega))
    (rowReg (by omega)) (rowReg (by omega)) (rowReg (by omega)) (rowReg hs)

/-- Compute the common row after the initial repair. -/
theorem ensembleCommon (hs : 10 < s) : Clean s ArrayEnsembleTransfer.common :=
  ensembleCrossing (rowReg (by omega)) (rowReg (by omega)) ensembleRows (rowReg hs)
    (rowReg (by omega)) (rowReg (by omega))

/-- Subtract the successor of the path counter. -/
theorem ensembleNextHeight (hs : 12 < s) : Clean s ArrayEnsembleTransfer.nextHeight :=
  (rowReg (by omega)).sub (rowReg hs).succ

/-- Look up residual demand at each candidate, falling back to the request. -/
theorem ensembleDestination (hs : 6 < s) : Clean s ArrayEnsembleTicks.destination :=
  (rowReg hs).first (rowReg (by omega))
    (ifLE (lookup ℕ 4 idx) (lit 0) (lit 0) (lit 1))

end Clean

namespace CleanCmd

open Clean

/-- Install a clean level and a named site before the continuation. -/
theorem ensembleCallAt {level : ArrayRows.NatExpr} {site : ℕ} {cmd : Stmt}
    (hl : Clean 24 level) (hs : site < 24) (hc : CleanCmd cmd) :
    CleanCmd (ArrayEnsembleTransfer.callAt level site cmd) :=
  seq (assign hl 13) (seq (assign (rowReg hs) 14) hc)

/-- Save the extremal rows and test whether the repair is needed. -/
theorem ensembleChoose : CleanCmd ArrayEnsembleTransfer.choose :=
  seq (assign (ensembleFirstRow true (by decide)) 15)
    (seq (assign (ensembleFirstRow false (by decide)) 16)
      (seq (assign (ensembleTrigger (by decide)) 20)
        (seq ensembleZeroOperand (branch ensembleZeroOperand ensembleRepair))))

/-- Start at the separating height and destination. -/
theorem ensembleStart : CleanCmd ArrayEnsembleTransfer.start :=
  ensembleCallAt (rowReg (by decide)) (by decide) ensembleChoose

/-- Each descent reads the saved height and uses the same scratch frontier. -/
theorem ensemblePath (high : Bool) : CleanCmd (ArrayEnsembleTransfer.path high) :=
  traverse (rowReg (by decide)) 12 (ensembleCallAt (ensembleNextHeight (by decide))
    (endpoint_lt high (by decide)) (ensemblePrepare high))

/-- Save the common row across both descents before moving it. -/
theorem ensembleFinish : CleanCmd ArrayEnsembleTransfer.finish :=
  seq (assign (ensembleCommon (by decide)) 11) (seq (ensemblePath true)
    (seq (ensemblePath false) (frameMove (by decide) (by decide) (by decide))))

/-- Execute a transfer between distinct sites. -/
theorem ensembleDistinct : CleanCmd ArrayEnsembleTransfer.distinct :=
  seq (assign (ensembleHeight (by decide)) 10) (seq ensembleStart ensembleFinish)

/-- Include both orders of distinct sites and the equality branch. -/
theorem ensembleTransfer : CleanCmd ArrayEnsembleTransfer.transfer :=
  branch (branch ensembleZeroOperand ensembleDistinct) ensembleDistinct

/-- Read and update the same natural table entry. -/
theorem ensembleDecrement : CleanCmd ArrayEnsembleTicks.decrement := by
  have dest : Clean 24 (ArrayRows.reg 9) := rowReg (by decide)
  exact store (lookup ℕ 4 dest).pred (offset 4 dest)

/-- Save the destination before consuming a unit of demand. -/
theorem ensembleTick : CleanCmd ArrayEnsembleTicks.tick :=
  seq (assign (ensembleDestination (by decide)) 9) (seq ensembleDecrement ensembleTransfer)

/-- The loop bound is the insertion row count. -/
theorem ensembleTicks : CleanCmd ArrayEnsembleTicks.ticks :=
  traverse insertRowCount 8 ensembleTick

/-- The entire ensemble request has regular code and direct real writes. -/
theorem ensembleCommand : CleanCmd ArrayEnsembleTicks.command :=
  seq ensembleInsert ensembleTicks

end CleanCmd
end OnlineMetricMatching.PathAllocation.LocalArrays
