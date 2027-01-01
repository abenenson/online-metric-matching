module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatchLoop
public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArraySelected
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayDraw

/-! One chronological arrival. The plan uses the input metric. The selected
row uses the levels and leaf metric of the sampled hierarchy. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRowCycle

open LocalArrays ArrayLayout
open ArrayEnsembleTests (order)
open scoped Classical

def init : Stmt := .seq ArrayPlanStart.start ArraySelected.init

def rowExpr (run : Fin 2) : Expr Scope.empty ℕ := ArrayDraw.ensemble (Expr.lit run.val)

def siteExpr : Expr Scope.empty ℕ := ArraySites.siteIndex (Expr.scalar ℕ 0).request

def header (run : Fin 2) : Stmt :=
  .seq ((Expr.lit run.val).assign 4 1) (.seq ((rowExpr run).assign 4 2) (siteExpr.assign 4 3))

def cycle (solve : Fin 2 → Stmt) (run : Fin 2) : Stmt :=
  .seq (ArrayBatch.batch solve run) (.seq (header run) ArraySelected.command)

def room (run : Fin 2) : ℕ :=
  2*(4+(Expr.lit (Γ := Scope.empty) run.val).extra) +
  2*(4+(rowExpr run).extra) + 2*(4+siteExpr.extra)

def budget (cost : ℕ → ℕ) (k : ℕ) :=
  ArrayBatch.budget cost k + ArraySelected.budget k + ArrayDraw.budget k + (room 0 + room 1)

theorem budget_poly {cost : ℕ → ℕ} (hc : RunningTime.RAM.Poly cost) :
    RunningTime.RAM.Poly (budget cost) :=
  .add (.add (.add (ArrayBatch.budget_poly hc) ArraySelected.budget_poly)
    ArrayDraw.budget_poly) (.const _)

/-- Only the pieces independent of the solver require uniform checks. -/
structure Static (Q : ℕ → ScalarChecks) (u : Input) (run : Fin 2) : Prop where
  basic : Watch.Basic (Q u.k)
  start : ∀ m, init.checks (Q u.k) u m
  reset : ∀ m, ArrayPlanStart.reset.checks (Q u.k) u m
  count : ∀ m, ((ArrayControls.M (Γ := Scope.empty)).code () 4).checks (Q u.k) u m
  prepare : ∀ m, ArrayPoolProgram.prepare.checks (Q u.k) u m
  finish : ∀ m, ArrayPoolProgram.finish.checks (Q u.k) u m
  pass : ∀ m, ((Expr.lit run.val).assign 4 1).checks (Q u.k) u m
  row : ∀ m, ((rowExpr run).assign 4 2).checks (Q u.k) u m
  site : ∀ m, (siteExpr.assign 4 3).checks (Q u.k) u m
  selected : ∀ m, ArraySelected.command.checks (Q u.k) u m

theorem Static.free (u : Input) (run : Fin 2) : Static (fun _ ↦ Watch.free) u run := by
  refine ⟨Watch.free_basic, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun m ↦ Watch.free_checks u m _

variable {X L : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype L]
  {n b : ℕ} {u : Input} {a m : Mem} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
  {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}
  {h : ArrayBatch.Inputs u b v f x e D run Ω y} {r : Fin (u.k^24 * u.k^8)} {i : ℕ}

/-- No restriction on the previous answers or scratch registers. -/
structure Inv (h : ArrayBatch.Inputs u b v f x e D run Ω y)
    (r : Fin (u.k^24 * u.k^8)) (i : ℕ) (a : Mem) : Prop where
  marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j
  plan : letI := order e
         ArrayPool.PlanData a b u.k (base u.k 0) e (h.trace.plan (i*u.k^8))
  time : i ≤ Fintype.card L
  selected :
    letI := order e
    letI : ScanOrder L := ⟨_, f⟩
    let g := (ConcreteEngine.engine X h.hk).batched D Ω v h.hk
    letI := (SampleTree.H D Ω).leafMetric
    ArraySelected.Holds u a (g.policy v Prod.fst) (ArrayEnsembleTests.L e D Ω) r y time

/-- Number of the copy serving chronological arrival i in the final tuple. -/
def answer (h : ArrayBatch.Inputs u b v f x e D run Ω y)
    (r : Fin (u.k^24 * u.k^8)) (i : Fin n) : ℕ :=
  letI := order e
  letI : ScanOrder L := ⟨_, f⟩
  let hn := h.hnm.trans_eq h.hm
  let g := (ConcreteEngine.engine X h.hk).batched D Ω v h.hk
  letI := (SampleTree.H D Ω).leafMetric
  (f (((g.policy v Prod.fst).row (ArrayEnsembleTests.L e D Ω) r).run
    (Transport.newest n y) hn i.rev)).val

end OnlineMetricMatching.PathAllocation.ArrayRowCycle
