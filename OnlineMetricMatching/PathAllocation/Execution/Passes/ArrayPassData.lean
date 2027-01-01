module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatchLoop
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRawDraw
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassSpec

/-!
# Chronological data for a sampled service pass

`Executes` describes the command on the data available to the batch loop.
The engine uses the integer metric, while the ensemble uses the sampled leaf metric.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPassData

open LocalArrays
open scoped Classical

/-- A pass reads the current marks and the row selected by the cache. Only the
observed prefix constrains the chronological stream, even for an empty prefix. -/
def Executes (Q : ℕ → ScalarChecks) (pass : Fin 2 → Stmt) (cost : ℕ → ℕ) : Prop :=
  ∀ {X L : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype L]
    {n : ℕ} {u : Input} {b : ℕ} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
    {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
    {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
    (h : ArrayBatch.Inputs u b v f x e D run Ω y),
    1 ≤ u.m → ∀ a : Mem, cost u.k ≤ b →
    (∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j) →
    ∀ r : Fin (u.k^24 * u.k^8),
    (∀ m : Mem, (ArrayDraw.ensemble (Γ := Scope.empty) (Expr.lit run.val)).eval u m () =
      r.val) →
    letI : ScanOrder X := ⟨_, e.symm⟩
    letI : ScanOrder L := ⟨_, f⟩
    let g := (ConcreteEngine.engine X h.hk).batched D Ω v h.hk
    let hn := h.hnm.trans_eq h.hm
    letI := (SampleTree.H D Ω).leafMetric
    let P := g.policy v Prod.fst
    let H := (SampleTree.H D Ω).levels e.symm
    (pass run).Safe u b a ∧ (pass run).checks (Q u.k) u a ∧
      ∀ i : Fin n, ((pass run).run u a).nat (2*(8+i.rev.val)+1) =
        (f ((P.row H r).run (Transport.newest n y) hn i)).val

end OnlineMetricMatching.PathAllocation.ArrayPassData
