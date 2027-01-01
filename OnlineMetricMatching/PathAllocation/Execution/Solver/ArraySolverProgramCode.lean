module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatch
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayVisitCounts
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayWeightFill

/-!
# Array program for one service call

`solve` uses four named scalar slots. The first two identify the prefix,
the third counts rounds and the fourth scans tables. `Tests` covers the
fixed code. Only real table writes need the values described by `Weights`
and the constant one.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySolverProgram

open LocalArrays ArrayLayout
open ArrayPacket (packet)

/-- Exact iteration count from the fixed controls. -/
def rounds : Expr Scope.empty ℕ := ArrayControls.T ArrayControls.U

/-- Initialize the padded weights and reset all site counters. -/
def start (run : Fin 2) : Stmt :=
  .seq (.initWeights run) ArrayVisitCounts.init

/-- Save the ordered action and its visit before computing the next weights. -/
def body (run : Fin 2) : Stmt :=
  .seq (.seq (ArrayReplyCommand.command run) ArrayVisitCounts.update)
    (.seq (ArrayWeightFill.fill packet run) (.copyWeights run))

/-- The loop index is also the first-round test for the visit counters. -/
def loop (run : Fin 2) : Stmt := rounds.traverse 4 roundSlot (body run)

/-- Emit the grid service in natural slice three. -/
def solve (run : Fin 2) : Stmt :=
  .seq (start run) (.seq (loop run) ArrayVisitCounts.emit)

/-- Interpreter size bound, including scratch for evaluating the loop length. -/
def cost (k : ℕ) : ℕ :=
  ArrayWeightFill.budget packet k + ArrayVisitCounts.budget k + 2 * (4 + rounds.extra)

theorem cost_poly : RunningTime.RAM.Poly cost :=
  ((ArrayWeightFill.budget_poly packet).add ArrayVisitCounts.budget_poly).add (.const _)

/-- Static checks at all memories. The four natural commands are checked whole.
The real fills separate evaluation of their expressions from the final store. -/
structure Tests (Q : ScalarChecks) (u : Input) (run : Fin 2) : Prop where
  count : Watch.Tests Q u (ArrayWeightFrame.count run)
  current : Watch.Tests Q u ((baseE 0).offset fillSlot).address
  next : Watch.Tests Q u ((baseE 1).offset fillSlot).address
  one : Watch.Tests Q u (Expr.lit 1).cast
  source : Watch.Tests Q u (Expr.source ℝ (baseE 1) fillSlot)
  value : Watch.Tests Q u (ArrayWeightFill.value packet run)
  length : Watch.Tests Q u rounds
  init : ∀ m, ArrayVisitCounts.init.checks Q u m
  reply : ∀ m, (ArrayReplyCommand.command run).checks Q u m
  update : ∀ m, ArrayVisitCounts.update.checks Q u m
  emit : ∀ m, ArrayVisitCounts.emit.checks Q u m

/-- The only varying real outputs checked at table writes are the actual weights. -/
def Weights (Q : ℕ → ScalarChecks) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
    {t : ℕ} {u : Input} {a : Mem} {b : ℕ} {e : Fin (Fintype.card X) ≃ X}
    {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (h : ArrayGameInput.Context u a 4 b e run G),
    ∀ j ≤ SolverSettings.T (SolverCaps.U u.k), ∀ l i, Watch.Accepts (Q u.k)
      ((ArraySolverData.oracle G h.nonempty).weights (ArraySolverData.eta u.k) j l i)

theorem tests_free (u : Input) (run : Fin 2) : Tests Watch.free u run :=
  ⟨Watch.tests_free u _, Watch.tests_free u _, Watch.tests_free u _, Watch.tests_free u _,
    Watch.tests_free u _, Watch.tests_free u _, Watch.tests_free u _,
    fun _ ↦ Watch.free_checks .., fun _ ↦ Watch.free_checks ..,
    fun _ ↦ Watch.free_checks .., fun _ ↦ Watch.free_checks ..⟩

end OnlineMetricMatching.PathAllocation.ArraySolverProgram
