module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInputPrefix
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPlanStart
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayWatch
public import OnlineMetricMatching.PathAllocation.Service.ConcreteEngine

/-! The sampled solver's command interface and the physical batch traversal. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayBatch

open LocalArrays ArrayLayout

/-- One invocation reads the current prefix and pooled plan and writes the
concrete engine's ticks. Both enclosing counters are protected. -/
def Solves (Q : ℕ → ScalarChecks) (solve : Fin 2 → Stmt) (budget : ℕ → ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
    {t : ℕ} {u : Input} {a : Mem} {b : ℕ} {e : Fin (Fintype.card X) ≃ X}
    {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (h : ArrayGameInput.Context u a 4 b e run G),
    budget u.k ≤ b → a.nat 0 = t / u.k^8 → a.nat 2 = t % u.k^8 →
    (∀ x, (ScanOrder.index x).val = (e.symm x).val) →
    Watch.Spec (Q u.k) u b 2 {3,5,6} {0,1} a (solve run) ∧
      ∀ x, entry ℕ ((solve run).run u a) (base u.k 3 + (e.symm x).val) =
        (ConcreteEngine.engine X h.hk).run G h.nonempty h.hcap x

/-- One unit of virtual service and its corresponding physical withdrawals. -/
def unit (solve : Fin 2 → Stmt) (run : Fin 2) : Stmt :=
  .seq ArrayPoolProgram.prepare (.seq (solve run) ArrayPoolProgram.finish)

/-- Start with zero withdrawals, then process every unit of the request. -/
def batch (solve : Fin 2 → Stmt) (run : Fin 2) : Stmt :=
  .seq ArrayPlanStart.reset (ArrayControls.M.traverse 4 substepSlot (unit solve run))

/-- Include the fixed scratch extent of the loop count expression. -/
def budget (cost : ℕ → ℕ) (k : ℕ) : ℕ :=
  cost k + ArrayGameInput.budget k + ArrayPlanStart.budget k +
    2 * (4 + (ArrayControls.M (Γ := Scope.empty)).extra)

theorem budget_poly {cost : ℕ → ℕ} (hc : RunningTime.RAM.Poly cost) :
    RunningTime.RAM.Poly (budget cost) :=
  .add (.add (.add hc ArrayGameInput.budget_poly) ArrayPlanStart.budget_poly) (.const _)

end OnlineMetricMatching.PathAllocation.ArrayBatch
