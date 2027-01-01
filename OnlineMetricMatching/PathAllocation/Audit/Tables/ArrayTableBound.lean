module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayMarkAudit
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayMarkHeights
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassSpec
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverProgram

/-!
# One height for both passes and the intervening marker

`weights` includes the final solver iterate. `marker` checks the executed
marker from the auxiliary answers alone, assuming the fixed syntax checks.
Both use the table policy `Q` at the original input size.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayTableBound

open LocalArrays ArrayMarkProgram

/-- Common rational height for odd real writes. -/
def A (k : ℕ) : ℕ := 2 + ArrayMarkHeights.H k + OracleBits.bits (SolverCaps.U k)

/-- The bound is independent of the tape, prefix and solver round. -/
theorem A_poly : RunningTime.RAM.Poly A :=
  ((RunningTime.RAM.Poly.const 2).add ArrayMarkHeights.H_poly).add
    (OracleBits.bits_poly SolverCaps.U_poly)

/-- Check real table destinations at the common height. -/
def Q (k : ℕ) : ScalarChecks := Heights.tables (A k)

/-- Scratch operations pass the table policy. -/
theorem basic (k : ℕ) : Watch.Basic (Q k) := Watch.basic_tables (A k)

/-- A representation at any smaller height suffices. -/
theorem accepts {k L : ℕ} {x : ℝ} (h : Fits L x) (le : L ≤ A k) :
    Watch.Accepts (Q k) x :=
  Watch.accepts_tables (h.mono le)

/-- Initial and padding weights pass at every size. -/
theorem one (k : ℕ) : Watch.Accepts (Q k) 1 :=
  accepts Fits.one (Nat.zero_le _)

/-- Every active weight passes, including the last round's output. -/
theorem weights : ArraySolverProgram.Weights Q := by
  classical
  intro X _ _ _ _ t u a b e run G h j hj l i
  have heights := ArraySolverData.heights h h.nonempty
  exact accepts (heights.weight j hj l i) (Nat.le_add_left ..)

private theorem mark_accepts {k : ℕ} {x : ℝ} (h : Fits (ArrayMarkHeights.H k) x) :
    Watch.Accepts (Q k) x :=
  accepts h ((Nat.le_add_left _ 2).trans (Nat.le_add_right ..))

/-- The auxiliary copy numbers determine the only required initial cells.
The integer cost can be zero, including for coincident copies. -/
theorem marker (static : ∀ u : Input, ArrayMarkAudit.Static (Q u.k) u) :
    ArrayPassSpec.MarkerOK Q := by
  intro k T hk _ _ X S _ _ _ _ v hv _ hs g f D hd hD ω n x hn u desc m b hb a ans
  have size := desc.size
  subst k
  have room : ArraySites.budget u.k ≤ b := by
    unfold ArrayMarkProgram.budget at hb
    unfold ArraySites.budget
    omega
  have ctx := ArrayPolicy.context hk v hv f D hs g hd hn desc room
  have rows := desc.rows
  let := rounded X hk
  let d := fun i : Fin n ↦ D.dist (x i.rev) (v (a i.rev))
  let E : Env X n u b := {
    x := x ∘ Fin.rev
    a := fun i ↦ d i
    ans := fun i ↦ (f (a i.rev)).val
    nonneg := fun _ ↦ Nat.cast_nonneg _
    rows := rows
    size := hn.trans hs
    pos := hk
    bound := hb
    copy := by
      intro Γ mem z i j t hi hj
      have h := ctx.requestCopy (r := t.rev) (c := a t.rev)
        (by rw [Fin.rev_rev]; exact hi) hj (i := i) (j := j) (a := mem) (s := 4) (z := z)
      exact ⟨⟨h.ok, trivial⟩, congrArg (Nat.cast : ℕ → ℝ) h.eval⟩
    pair := by
      intro Γ mem z i j t r hi hj
      have h := ctx.requests (r := t.rev) (t := r.rev) (i := i) (j := j) (a := mem) (s := 4)
        (z := z) (by rw [Fin.rev_rev]; exact hi) (by rw [Fin.rev_rev]; exact hj)
      exact ⟨⟨h.ok, trivial⟩, (congrArg (Nat.cast : ℕ → ℝ) h.eval).trans (hd _ _).symm⟩ }
  have costs : ∀ i, ∃ z : ℕ, z ≤ u.k ^ 2 ∧ E.a i = z :=
    fun i ↦ ⟨d i, hD _ _, rfl⟩
  exact ArrayMarkAudit.program_checks E (basic _) (static u) ans
    (fun i ↦ mark_accepts (ArrayMarkHeights.a_fits E costs i))
    (fun _ hl ↦ mark_accepts (ArrayMarkHeights.threshold_fits hl))
    (fun i ↦ mark_accepts (ArrayMarkHeights.output_fits E costs i))

end OnlineMetricMatching.PathAllocation.ArrayTableBound
