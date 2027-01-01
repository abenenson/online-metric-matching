module

public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverProgram
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayChronologyPass
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassSpecCompose
public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayCleanPolicy

/-!
# A fixed array program for path allocation

The two passes use the same solver with different draws. The first supplies
the labels from which the marker computes the second pass's input.
`large` identifies the resulting virtual transcript. `implementation` includes
the cutoff, physical repair, copy-out and a sweep of the real workspace.
The sweep depth is chosen once for all component sizes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayTime

open LocalArrays RunningTime RunningTime.RAM
open RunningTime.Doubling (LocalInput PolicyFrame respondCmd)

/-- One chronological traversal, with the solver's four named scalar slots. -/
def pass : Fin 2 → Stmt := ArrayChronology.pass ArraySolverProgram.solve

/-- Include the reads from the component tape. -/
def passBudget : ℕ → ℕ :=
  ArrayPassData.budget (ArrayChronology.budget ArraySolverProgram.cost)

/-- Simulate, compute marks, then serve the same prefix using the second draw. -/
def cmd : Stmt := ArrayPassSpec.command pass

/-- The two passes reuse the workspace on either side of the marker. -/
def budget : ℕ → ℕ := ArrayPassSpec.budget passBudget

/-- Each draw implements the sampled service on the entire observed prefix. -/
theorem passes : ArrayPassSpec.Passes (fun _ ↦ Watch.free) pass passBudget :=
  ArrayChronology.passes_free ArraySolverProgram.free

/-- The marked second pass supplies exactly the virtual labels used by replay. -/
theorem large : ArrayPolicy.Large cmd budget :=
  ArrayPassSpec.large passes ArrayPassSpec.markerOK_free

/-- A polynomial bound on addresses and loop counts, including the marker. -/
theorem budget_poly : Poly budget :=
  ArrayPassSpec.budget_poly (ArrayChronology.pass_budget_poly ArraySolverProgram.cost_poly)

/-- Fix the sweep depth after including dispatch and final label repair. -/
def depth : ℕ := (exists_clean_depth (ArrayPolicy.budget_poly budget_poly)).choose

/-- The address bound is inclusive, so the sweep length must strictly exceed it. -/
theorem depth_spec (k : ℕ) (hk : 1 ≤ k) : ArrayPolicy.budget budget k < (k + 1)^depth :=
  (exists_clean_depth (ArrayPolicy.budget_poly budget_poly)).choose_spec k hk

/-- The complete component command at a prescribed sweep depth. -/
def policyAt (d : ℕ) : Cmd := ArrayPolicy.cleanPolicy cmd d

/-- A worst-case tick bound for the component command. -/
def clockAt (d : ℕ) : ℕ → ℕ := ArrayPolicy.cleanClock cmd d budget

/-- A single program for all metrics, sizes, histories and tapes. -/
def programAt (d : ℕ) : Program := driver 29 40 (respondCmd (policyAt d))

/-- Each fixed sweep depth preserves polynomial time. -/
theorem clockAt_poly (d : ℕ) : Poly (clockAt d) :=
  ArrayPolicy.cleanClock_poly cmd d budget_poly

/-- Labels are copied before the sweep, so service works at every depth. -/
theorem implementationAt (d : ℕ) :
    TapePolicy.Implementation ArrayPolicy.cutoff 12 EngineSupply.constant
      (policyAt d) (clockAt d) :=
  ArrayPolicy.implementation_clean large d

/-- At any depth covering the workspace, the only real values left in memory
are zeros and the original values at their original addresses. -/
theorem cleaned_exec {d k T n : ℕ} (hd : depth ≤ d) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T)
    {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]
    (v : S → X) (hv : Function.Surjective v) (hm : 0 < Fintype.card S)
    (hs : Fintype.card S ≤ k) (g : TwoPass.Geometry X k) (f : S ≃ Fin (Fintype.card S))
    (p : Ports k T) (x : Fin n → X) (hn : n ≤ Fintype.card S) (s : State)
    (hi : LocalInput v f k p.tape x s) :
    Exec p (policyAt d) s (clockAt d k) (fun t ↦ PolicyFrame s t ∧
      (∀ j < s.nat 82, t.nat (s.nat 88 + j) =
        ((ArrayPolicy.command cmd).run (input s) (scratch s)).nat (8 + j)) ∧
      ∀ i, t.real i = 0 ∨ t.real i = s.real i) :=
  Stmt.cleaned_exec (c := ArrayPolicy.command cmd) (b := ArrayPolicy.budget budget)
    p (layout hi hn hs) hi.scratch hi.size
    (hi.rows.le.trans (hn.trans hs))
    (ArrayPolicy.final_safety large hk ht v hv hm hs g f p x hn s hi) 8 d
    ((depth_spec k hk).trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) hd))

/-- The component policy with a sweep covering every scratch address. -/
def policy : Cmd := policyAt depth

/-- The tick bound for that same policy. -/
def clock : ℕ → ℕ := clockAt depth

/-- The uniform program with the fixed clearing depth. -/
def program : Program := programAt depth

theorem clock_poly : Poly clock := clockAt_poly depth

/-- The tape interface for the concrete policy and its polynomial clock. -/
theorem implementation :
    TapePolicy.Implementation ArrayPolicy.cutoff 12 EngineSupply.constant policy clock :=
  implementationAt depth

end OnlineMetricMatching.PathAllocation.ArrayTime
