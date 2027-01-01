module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanMarkTrial
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayMarkAudit

/-!
# Height and destination certificates for the chronological marker

`ArrayMarkAudit.static_of_basic` discharges the fixed checks for any basic
policy. The score stores still require the value checks in `program_checks`.
`ArrayMarkProgram.program_regular` bounds all writes given the source and
table checks on a safe execution.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays ArrayMarkProgram

namespace LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {i : Expr Γ ℕ}

/-- Shared logical index for the two banks. -/
theorem markRow (hi : Clean s i) : Clean s (row i) := (lit 8).add hi

/-- Natural flags start after the copy numbers. -/
theorem markFlag (hi : Clean s i) : Clean s (flag i) := ((lit 8).add k).add hi

/-- The first pass supplies a natural copy number. -/
theorem markCost (hi : Clean s i) : Clean s (ArrayMarkProgram.cost i) :=
  (hi.requestCopy (table ℕ hi.markRow)).cast

/-- Number of iterations of the level loop. -/
theorem markCount : Clean s ArrayMarkProgram.count :=
  (ceilLog 2 ((lit 2).mul ((k.mul k).mul k))).succ

/-- Common reciprocal used by every scale. -/
theorem markFactor : Clean s factor :=
  (lit 1).cast.div ((lit 10).add (ceilLog 2 (k.mul k))).cast

/-- Both exponents use the same level slot. -/
theorem markScale (p : ℕ) (h : 0 < s) : Clean s (scale p) :=
  (markFactor.powLitR p).mulR ((lit 2).cast.powR (scalar h))

/-- Availability reads the candidate's flag and compares two requests. -/
theorem markCandidate (h : 1 < s) : Clean s (ArrayMarkTrial.available operands) :=
  markAvailable (e := operands) (table ℕ idx.markFlag)
    ((idx.requests (scalar h).outer).cast.indicator (markScale 3 (Nat.zero_lt_of_lt h)).outer)
    idx.markCost (markScale 10 (Nat.zero_lt_of_lt h))

/-- The actual trial uses only the level and time scalars. -/
theorem markDecision (h : 1 < s) : Clean s (ArrayMarkTrial.chosen operands) := by
  have hd := markScale 10 (Nat.zero_lt_of_lt h)
  have hx := (scalar (Γ := Scope.empty) h).markCost
  exact markChosen (e := operands) (scalar h) hx hd
    (markStep hd (markTrialMass (markCandidate h) idx.markCost hx))

/-- Bind the candidate to slot three. Its value in the original memory is
still present at the start of expression evaluation. -/
theorem markAtCursor {x : Expr Scope.empty.indexed ℕ} (hx : Clean s x) (h : 3 < s) :
    Clean s (atCursor x) := by
  obtain ⟨y, eq, ⟨p, hp, tame⟩, recover⟩ := hx.tame
  refine ⟨⟨atCursor y, fun _ t ↦ eq ((), 3) t, ⟨p, hp, ?_⟩, ?_⟩,
    fun _ t ↦ hx.direct ((), 3) t⟩
  · intro L b u a v s loc t m hb le r ok room orig ctx src
    exact tame (v := ((), a.nat 6)) (loc := ((), 3)) hb le
      ⟨r.le, r.base, trivial, ok.1.trans_le r.le, r.base.choose_spec.keep ℕ ok.1⟩
      ok.2 room orig trivial src
  · intro u a v b loc t m r room safe
    exact ⟨h, recover (v := ((), a.nat 6)) (loc := ((), 3))
      ⟨r.le, r.base, trivial, h.trans_le r.le, r.base.choose_spec.keep ℕ h⟩ room safe⟩

/-- Read the previous flag at the update cursor. -/
theorem markOldFlag (h : 3 < s) : Clean s oldFlag :=
  table ℕ (scalar h).markFlag

/-- Read the running maximum from the real bank. -/
theorem markOldScore (h : 1 < s) : Clean s oldScore :=
  table ℝ (scalar h).markRow

/-- Only the successful branch can add a spent row. -/
theorem markNewFlag (h : 3 < s) : Clean s newFlag := by
  have ht : Clean s time := scalar (by omega)
  have hc : Clean s cut := scalar (by omega)
  have hi : Clean s cursor := scalar h
  have old := markOldFlag h
  exact ifLE hc ht (ifLE ht hi (lit 1)
    (ifLE hi.succ hc (old.larger ((markCandidate (by omega)).markAtCursor h)) old)) old

/-- Update the maximum in scratch before its indirect store. -/
theorem markRaise (h : 2 < s) : Clean s raiseScore := by
  have old := markOldScore (s := s) (by omega)
  exact ifLE (scalar h) (scalar (by omega : 1 < s))
    (old.larger (markScale 10 (by omega))) old

/-- Final rescaling and positive floor. -/
theorem markFinish (h : 1 < s) : Clean s finishScore :=
  ((lit 1).cast.div k.cast).larger ((markFactor.powLitR 6).mulR (markOldScore h))

end LocalArrays.Clean

namespace LocalArrays.CleanCmd

/-- The indirect store of a flag is in the natural bank. -/
theorem markFlags {x : NatE} (hx : Clean 4 x) : CleanCmd (flags x) :=
  store hx (Clean.markFlag (Clean.scalar (by decide : 3 < 4)))

theorem markReset : CleanCmd reset :=
  traverse Clean.n 3 (markFlags (Clean.lit 0))

theorem markSave : CleanCmd save :=
  assign (Clean.markDecision (by decide : 1 < 4)) 2

theorem markSpend : CleanCmd spend :=
  traverse (Clean.scalar (by decide : 1 < 4)).succ 3 (markFlags (Clean.markNewFlag (by decide)))

end LocalArrays.CleanCmd

/-- All fixed tests hold on every input, independently of the score values. -/
theorem ArrayMarkAudit.static_of_basic {Q : ScalarChecks} (basic : Watch.Basic Q) (u : Input) :
    ArrayMarkAudit.Static Q u where
  rows := (Clean.n (s := 4)).tests basic
  levels := (Clean.markCount (s := 4)).tests basic
  address := (Clean.scalar (by decide : 1 < 4)).markRow.address.tests basic
  initial := (Clean.scalar (by decide : 1 < 4)).markCost.tests basic
  raise := (Clean.markRaise (by decide : 2 < 4)).tests basic
  finish := (Clean.markFinish (by decide : 1 < 4)).tests basic
  reset _ := CleanCmd.markReset.checked basic
  save _ := CleanCmd.markSave.checked basic
  spend _ := CleanCmd.markSpend.checked basic

namespace ArrayMarkProgram

/-- Real stores use the table premise of regularity at their odd destinations. -/
theorem scores_regular {x : RealE} (hx : Clean 4 x) : Regular (scores x) :=
  Regular.storeReal hx (Clean.markRow (Clean.scalar (by decide : 1 < 4)))

theorem sweep_regular {x : RealE} (hx : Clean 4 x) : Regular (sweep x) :=
  Regular.traverse (Clean.n (s := 4)).tame 1 (scores_regular hx)

theorem arrival_regular : Regular arrival :=
  CleanCmd.markSave.regular.seq
    ((scores_regular (Clean.markRaise (by decide))).seq CleanCmd.markSpend.regular)

theorem oneLevel_regular : Regular oneLevel :=
  CleanCmd.markReset.regular.seq (Regular.traverse (Clean.n (s := 4)).tame 1 arrival_regular)

/-- The full marker has a polynomial write bound under the regularity premises. -/
theorem program_regular : Regular program :=
  (sweep_regular (Clean.markCost (Clean.scalar (by decide : 1 < 4)))).seq
    ((Regular.traverse (Clean.markCount (s := 4)).tame 0 oneLevel_regular).seq
      (sweep_regular (Clean.markFinish (by decide))))

end ArrayMarkProgram
end OnlineMetricMatching.PathAllocation
