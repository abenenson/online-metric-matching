module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayChronology
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayRowCycleStep
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassDataReduction

/-!
# The sampled service on every observed prefix

`executes` instantiates the traversal with the plan and selected row carried
between arrivals. `passes` identifies its output on each draw of the component
tape. For the unrestricted policy, `passes_free` needs only the solver contract.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayChronology

open LocalArrays
open RunningTime.RAM (Poly)

private def natOnly : Stmt → Bool
  | .setN .. => true
  | .seq c d => natOnly c && natOnly d
  | .loop _ c => natOnly c
  | _ => false

private theorem checks {P : ScalarChecks} (basic : Watch.Basic P) (u : Input) (m : Mem)
    (c : Stmt) (h : natOnly c = true) : c.checks P u m := by
  induction c generalizing m with
  | setN => rw [Stmt.checks]; exact basic.nat ..
  | setR | branch => contradiction
  | seq c d ih jh =>
    rw [natOnly, Bool.and_eq_true] at h
    rw [Stmt.checks]
    exact ⟨ih _ h.1, jh _ h.2⟩
  | loop _ c ih =>
    rw [Stmt.checks]
    exact ⟨basic.loop .., fun _ _ ↦ ih _ h⟩

/-- Computing the odd destination and copying the natural label use only
natural writes and loops, so the basic policy suffices in every memory. -/
theorem store_checks {P : ScalarChecks} (basic : Watch.Basic P) (u : Input) (m : Mem) :
    storeAnswer.checks P u m :=
  checks basic u m storeAnswer (by decide)

variable {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}

/-- The loop returns the final row's labels in chronological order for any
admissible prefix. All checks outside the row cycle follow from its basic policy. -/
theorem executes (ok : ArrayBatch.Solves Q solve cost)
    (static : ∀ u run, ArrayRowCycle.Static Q u run) :
    ArrayPassData.Executes Q (pass solve) (budget cost) := by
  intro X L _ _ _ _ n u b v f x e D run Ω y h hu a hb marks r draw
  have st := static u run
  have room : ArrayRowCycle.budget cost u.k ≤ b := hb
  have layout := (ArraySelected.bounds (ArrayRowCycle.bounds room run).2.1).2.2.2
  obtain ⟨start, initial⟩ := ArrayRowCycle.init_spec h r room st marks
  obtain ⟨safe, checked, _, labels⟩ := traverse
    (start := ArrayRowCycle.init) (step := ArrayRowCycle.cycle solve run)
    (N := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}) (R := {0,1})
    st.basic layout h.hn (h.hnm.trans h.hmk)
    (fun m ↦ st.basic.nat u m (.direct 8) .rows) (store_checks st.basic u)
    (ArrayRowCycle.Inv h r) (ArrayRowCycle.answer h r)
    ⟨start.safe, start.checked, initial⟩
    (fun i _ idx old ↦ ArrayRowCycle.cycle_spec h hu ok room st draw i.isLt idx old)
    (fun old fr ↦ old.through_frame fr) (fun old hj w ↦ old.through_answer hj w)
  refine ⟨safe, checked, fun i ↦ ?_⟩
  have label := labels i.rev
  unfold ArrayRowCycle.answer at label
  rw [Fin.rev_rev] at label
  exact label

/-- Without scalar restrictions the cycle's static checks are automatic. -/
theorem executes_free (ok : ArrayBatch.Solves (fun _ ↦ Watch.free) solve cost) :
    ArrayPassData.Executes (fun _ ↦ Watch.free) (pass solve) (budget cost) :=
  executes ok ArrayRowCycle.Static.free

/-- The address and loop bound including the tape reads remains polynomial. -/
theorem pass_budget_poly (hc : Poly cost) : Poly (ArrayPassData.budget (budget cost)) :=
  ArrayPassData.budget_poly (budget_poly hc)

/-- Either pass on the component tape implements its sampled service. -/
theorem passes (ok : ArrayBatch.Solves Q solve cost)
    (static : ∀ u run, ArrayRowCycle.Static Q u run) :
    ArrayPassSpec.Passes Q (pass solve) (ArrayPassData.budget (budget cost)) :=
  ArrayPassData.passes (executes ok static)

/-- The sampled pass with unrestricted scalar checks. -/
theorem passes_free (ok : ArrayBatch.Solves (fun _ ↦ Watch.free) solve cost) :
    ArrayPassSpec.Passes (fun _ ↦ Watch.free) (pass solve) (ArrayPassData.budget (budget cost)) :=
  ArrayPassData.passes (executes_free ok)

end OnlineMetricMatching.PathAllocation.ArrayChronology
