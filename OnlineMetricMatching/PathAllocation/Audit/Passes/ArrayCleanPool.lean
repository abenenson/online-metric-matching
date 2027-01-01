module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatch

/-!
# Height and direct-write certificates for transport

The selection fold and all row sums inherit certificates from their arguments.
The four fixed commands use the same fill cursor below scratch slot four.
`ArrayBatch.batch_regular` leaves only the selected solver call to the caller.
The four checks for `ArrayBatch.batch_spec` work under any basic policy.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays
open ArrayLayout (fillSlot substepSlot)

namespace LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {count base grid service i j v : Expr Γ ℕ}

/-- Read a plan entry at a computed row-major address. -/
theorem poolEntry (hc : Clean s count) (hb : Clean s base) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayPool.entry count base i j) :=
  table ℕ (hb.add (hi.rowMajor hc hj))

/-- Sum the original row across all columns. -/
theorem poolOldRow (hc : Clean s count) (hb : Clean s base) (hi : Clean s i) :
    Clean s (ArrayPool.oldRow count base i) :=
  hc.sumN (hc.outer.poolEntry hb.outer hi.outer idx)

/-- Compare the incumbent with the row visited in reverse order. -/
theorem poolSelectStep (hc : Clean s count) (hb : Clean s base) :
    Clean s (ArrayPool.selectStep count base) :=
  let hr := (hc.lift ℕ).sub (index ℕ).succ
  let row {x : Expr (Γ.push ℕ) ℕ} (hx : Clean s x) :=
    (hc.lift ℕ).poolOldRow (hb.lift ℕ) hx
  ifLE (row (acc ℕ)) (row hr) hr (acc ℕ)

/-- Select the pooling target by a natural fold. -/
theorem poolTarget (hc : Clean s count) (hb : Clean s base) :
    Clean s (ArrayPool.target count base) :=
  hc.foldN (lit 0) (hc.poolSelectStep hb)

/-- Choose between the current row and the pooling target. -/
theorem poolDest (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hi : Clean s i) : Clean s (ArrayPool.dest count base grid i) :=
  ifLE hg (hc.poolOldRow hb hi) hi (hc.poolTarget hb)

/-- Keep a contribution exactly when both indices agree. -/
theorem poolKeep (hi : Clean s i) (hj : Clean s j) (hv : Clean s v) :
    Clean s (ArrayPool.keep i j v) :=
  ifLE hi hj (ifLE hj hi hv (lit 0)) (lit 0)

/-- Sum the contributions to one pooled cell. -/
theorem poolPooled (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hi : Clean s i) (hj : Clean s j) : Clean s (ArrayPool.pooled count base grid i j) :=
  hc.sumN ((hc.outer.poolDest hb.outer hg.outer idx).poolKeep hi.outer
    (hc.outer.poolEntry hb.outer idx hj.outer))

/-- Compute the inventory of a pooled row. -/
theorem poolPooledRow (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hi : Clean s i) : Clean s (ArrayPool.pooledRow count base grid i) :=
  hc.sumN (hc.outer.poolPooled hb.outer hg.outer hi.outer idx)

/-- Mask out columns at or after the requested column. -/
theorem poolEarlier (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hi : Clean s i) (hj : Clean s j) : Clean s (ArrayPool.earlier count base grid i j) :=
  hc.sumN (ifLE hj.outer idx (lit 0) (hc.outer.poolPooled hb.outer hg.outer hi.outer idx))

/-- Clip the remaining demand to the pooled cell. -/
theorem poolUsed (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hs : Clean s service) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayPool.used count base grid service i j) :=
  ((table ℕ (hs.add hi)).sub (hc.poolEarlier hb hg hi hj)).smaller (hc.poolPooled hb hg hi hj)

/-- Sum withdrawals from one physical column. -/
theorem poolPhysical (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hs : Clean s service) (hj : Clean s j) :
    Clean s (ArrayPool.physical count base grid service j) :=
  hc.sumN (hc.outer.poolUsed hb.outer hg.outer hs.outer idx hj.outer)

/-- Compute a residual plan cell after service. -/
theorem poolNextPlan (hc : Clean s count) (hb : Clean s base) (hg : Clean s grid)
    (hs : Clean s service) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayPool.nextPlan count base grid service i j) :=
  (hc.poolPooled hb hg hi hj).sub (hc.poolUsed hb hg hs hi hj)

theorem poolGrid : Clean s (ArrayControls.G (Γ := Γ)) := k.pow 24

theorem poolCount : Clean s (ArrayControls.M (Γ := Γ)) := k.pow 8

theorem poolCursor (h : fillSlot < s) : Clean s ArrayPoolProgram.cursor := scalar h

theorem poolArea : Clean s ArrayPoolProgram.area := siteCount.mul siteCount

theorem poolTotals (h : fillSlot < s) : Clean s ArrayPoolProgram.totals :=
  siteCount.poolPooledRow (baseE 0) poolGrid (poolCursor h)

theorem poolResidual (h : fillSlot < s) : Clean s ArrayPoolProgram.residual :=
  siteCount.poolNextPlan (baseE 0) poolGrid (baseE 3)
    ((poolCursor h).divN siteCount) ((poolCursor h).modN siteCount)

theorem poolIncrement (h : fillSlot < s) : Clean s ArrayPoolProgram.increment :=
  (lookup ℕ 4 (poolCursor h)).add (siteCount.poolPhysical (baseE 0) poolGrid (baseE 3)
    (poolCursor h))

/-- A copy contributes to its diagonal cell in the initial plan. -/
theorem planContribution (h : fillSlot < s) : Clean s ArrayPlanStart.contribution :=
  (poolCursor h).outer.poolKeep (idx.siteIndex.rowMajor siteCount idx.siteIndex)
    (poolGrid.mul poolCount)

theorem planCell (h : fillSlot < s) : Clean s ArrayPlanStart.cell :=
  m.sumN (planContribution h)

end LocalArrays.Clean

namespace LocalArrays.CleanCmd

open Clean

/-- All plan fills use the same cursor and scratch frontier. -/
theorem poolWrite (i : ℕ) {len val : ArrayPoolProgram.NatExpr}
    (hl : Clean 4 len) (hv : Clean 4 val) : CleanCmd (ArrayPoolProgram.write i len val) :=
  fill (baseE i) hl hv (by decide)

/-- Prepare the vector of virtual inventories. -/
theorem poolPrepare : CleanCmd ArrayPoolProgram.prepare :=
  poolWrite 2 siteCount (poolTotals (by decide))

theorem poolStage : CleanCmd ArrayPoolProgram.stage :=
  poolWrite 1 poolArea (poolResidual (by decide))

theorem poolAccumulate : CleanCmd ArrayPoolProgram.accumulate :=
  poolWrite 4 siteCount (poolIncrement (by decide))

theorem poolInstall : CleanCmd ArrayPoolProgram.install :=
  poolWrite 0 poolArea (lookup ℕ 1 (poolCursor (by decide)))

/-- Stage the residual plan, accumulate withdrawals and install the plan. -/
theorem poolFinish : CleanCmd ArrayPoolProgram.finish :=
  poolStage.seq (poolAccumulate.seq poolInstall)

/-- Initialize the diagonal plan. -/
theorem planStart : CleanCmd ArrayPlanStart.start :=
  poolWrite 0 poolArea (planCell (by decide))

/-- Clear withdrawals at the beginning of a physical request. -/
theorem planReset : CleanCmd ArrayPlanStart.reset :=
  poolWrite 4 siteCount (lit 0)

end LocalArrays.CleanCmd

namespace ArrayBatch

open CleanCmd

/-- The repeated body needs regularity only for the solver selected by this run. -/
theorem batch_regular {solve : Fin 2 → Stmt} {run : Fin 2} (hs : Regular (solve run)) :
    Regular (batch solve run) :=
  planReset.regular.seq (Regular.traverse (Clean.poolCount (s := 4)).tame substepSlot
    (poolPrepare.regular.seq (hs.seq poolFinish.regular)))

variable {Q : ScalarChecks} {u : Input}

/-- The four checks below follow the order of the premises of `batch_spec`. -/
theorem resetCheck (basic : Watch.Basic Q) :
    ∀ m, ArrayPlanStart.reset.checks Q u m :=
  fun _ ↦ planReset.checked basic

theorem countCheck (basic : Watch.Basic Q) :
    ∀ m, ((ArrayControls.M (Γ := Scope.empty)).code () 4).checks Q u m :=
  fun _ ↦ (code (Clean.poolCount (s := 4))).checked basic

theorem prepCheck (basic : Watch.Basic Q) :
    ∀ m, ArrayPoolProgram.prepare.checks Q u m :=
  fun _ ↦ poolPrepare.checked basic

theorem finishCheck (basic : Watch.Basic Q) :
    ∀ m, ArrayPoolProgram.finish.checks Q u m :=
  fun _ ↦ poolFinish.checked basic

end ArrayBatch
end OnlineMetricMatching.PathAllocation
