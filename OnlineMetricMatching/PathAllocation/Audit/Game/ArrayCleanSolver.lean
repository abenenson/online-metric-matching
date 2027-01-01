module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverProgramCode

/-!
# Static checks for the service solver

`Fields` isolates the three expressions that inspect the game. The visit counter
commands and the reply store have direct real writes. The weight fills instead
use `Regular.fillReal`, so `regular` covers the whole program while `tests`
leaves the actual weights to the execution invariant.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCleanSolver

open LocalArrays ArrayLayout ArraySolverProgram
open ArrayVisitCounts (inputs)
open ArrayPacket (packet)
open Clean (lit idx)

/-- The three game expressions are evaluated above the four named slots. -/
structure Fields (run : Fin 2) : Prop where
  count : Clean 4 (ArrayWeightFrame.count run)
  reply : Clean 4 (ArrayGamePrice.reply (ArrayReplyCommand.mixed (Γ := Scope.empty) run))
  value : Clean 4 (ArrayWeightFill.value packet run)

variable {run : Fin 2}

private theorem cleanP {Γ : Scope} [ScopeHeight Γ] : Clean 4 (ArrayControls.P (Γ := Γ)) :=
  (Clean.k.add (lit 1)).pow 100

private theorem cleanRounds : Clean 4 rounds := by
  have x : Clean 4 (ArrayControls.U (Γ := Scope.empty)) := cleanP.pow 60
  have twice := (lit 2).mul x
  have flow := ((lit 100).mul x).mul
    (((twice.add (lit 2)).mul twice).add ((lit 2).mul (twice.pow 2)))
  have mix : Clean 4 (ArrayControls.mixModulus (ArrayControls.U (Γ := Scope.empty))) :=
    ((x.pow 2).mul ((lit 2).mul (x.pow 2))).mul
      (((lit 1).add (((lit 4).add ((lit 400).mul x)).add (lit 3))).add
        ((flow.add ((lit 3).mul twice)).add ((lit 4).mul x)))
  have rad := twice.mul ((x.mul ((lit 1).add mix)).pow 2)
  have mass := (((lit 100).mul x).mul ((rad.add (lit 1)).add rad)).add (lit 6)
  have mag := ((x.pow 2).mul (x.add ((mass.mul x).add (((lit 4).mul x).mul x)))).add (lit 1)
  exact (x.pow 2).mul (((lit 2).mul (x.pow 2)).mul ((mag.add (lit 1)).pow 2))

private theorem keep {Γ : Scope} [ScopeHeight Γ] {i j term : Expr Γ ℕ}
    (hi : Clean 4 i) (hj : Clean 4 j) (ht : Clean 4 term) :
    Clean 4 (ArrayTicks.keep i j term) :=
  hi.ifLE hj (hj.ifLE hi ht (lit 0)) (lit 0)

private theorem floorAt : Clean 4 (ArrayTicks.floorAt inputs) := by
  have live : Clean 4 inputs.live :=
    (lit 1).indicator (Clean.table ℕ
      ((((lit 8).add Clean.k).add ((lit 2).mul cleanP)).add idx))
  have grid : Clean 4 inputs.grid := Clean.k.pow 24
  have count : Clean 4 inputs.count := Clean.lookup ℕ 5 idx
  exact live.ifLE (lit 0) (lit 0)
    ((grid.outer.cast.mulR (count.cast.div cleanRounds.outer.cast)).floorUpTo grid.outer)

/-- Both scans use the same guarded floor. The first site receives the residue. -/
theorem service {query : Expr Scope.empty ℕ} (hq : Clean 4 query) :
    Clean 4 (ArrayTicks.service inputs query) :=
  (Clean.siteCount.sumN (keep idx hq.outer floorAt)).add
    (keep hq (Clean.lookup ℕ 6 (lit 0)) ((Clean.k.pow 24).sub (Clean.siteCount.sumN floorAt)))

private theorem cursor : fillSlot < 4 := by decide

/-- Reset every counter, including those for dead sites. -/
theorem init : CleanCmd ArrayVisitCounts.init :=
  CleanCmd.fill (Clean.baseE 5) Clean.siteCount (lit 0) cursor

/-- Write the first reply and increment the latest reply's count. -/
theorem update : CleanCmd ArrayVisitCounts.update := by
  have latest : Clean 4 ArrayVisitCounts.latest := Clean.lookup ℕ 6 (lit 1)
  have first : Clean 4 ArrayVisitCounts.firstSite :=
    (Clean.scalar (by decide)).ifLE (lit 0) latest (Clean.lookup ℕ 6 (lit 0))
  exact (CleanCmd.store first (Clean.offset 6 (lit 0))).seq
    (CleanCmd.store (Clean.lookup ℕ 5 latest).succ (Clean.offset 5 latest))

/-- Emit one service entry for each site. -/
theorem emit : CleanCmd ArrayVisitCounts.emit :=
  CleanCmd.fill (Clean.baseE 3) Clean.siteCount (service (Clean.scalar cursor)) cursor

/-- The destination of the ordered reply is fixed. -/
theorem reply (h : Fields run) : CleanCmd (ArrayReplyCommand.command run) :=
  CleanCmd.store h.reply (Clean.offset actions (lit 1))

private theorem source : Clean 4 (Expr.source ℝ (baseE 1) fillSlot) :=
  Clean.source ℝ (Clean.baseE 1) cursor

/-- Initialize real weights before resetting the natural counters. -/
theorem regular_start (h : Fields run) : Regular (start run) :=
  (Regular.fillReal (Clean.baseE 0) h.count (lit 1).cast cursor).seq init.regular

/-- Copy the entire next table, including its padding, into the current slice. -/
theorem regular_body (h : Fields run) : Regular (body run) := by
  have copy : Regular (Stmt.copyWeights run) := by
    unfold Stmt.copyWeights Expr.copySlice
    exact Regular.fillReal (Clean.baseE 0) h.count source cursor
  exact ((reply h).seq update).regular.seq
    ((Regular.fillReal (Clean.baseE 1) h.count h.value cursor).seq copy)

/-- Traverse the fixed number of rounds, using the named round counter. -/
theorem regular_loop (h : Fields run) : Regular (loop run) :=
  Regular.traverse cleanRounds.tame roundSlot (regular_body h)

/-- All writes of the service solver have a polynomial height bound. -/
theorem regular (h : Fields run) : Regular (solve run) :=
  (regular_start h).seq ((regular_loop h).seq emit.regular)

/-- Static checks hold for any basic policy, independently of memory contents. -/
theorem tests (h : Fields run) {Q : ScalarChecks} (hb : Watch.Basic Q) (u : Input) :
    ArraySolverProgram.Tests Q u run where
  count := h.count.tests hb
  current := ((Clean.baseE 0).addrOffset cursor).address.tests hb
  next := ((Clean.baseE 1).addrOffset cursor).address.tests hb
  one := (Clean.lit (s := 4) 1).cast.tests hb
  source := source.tests hb
  value := h.value.tests hb
  length := cleanRounds.tests hb
  init _ := init.checked hb
  reply _ := (reply h).checked hb
  update _ := update.checked hb
  emit _ := emit.checked hb

end OnlineMetricMatching.PathAllocation.ArrayCleanSolver
