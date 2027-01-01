module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayPolicyCommand

/-!
# Static checks for final labels and the size switch

`ArrayFinalLabels.clean_cmd` covers both the replay and the in-place packing
pass. Thus `ArrayPolicy.regular_command` requires regularity only for the large
branch, which may write real tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays

variable {Q : ScalarChecks} {u : Input} {a : Mem}

namespace ArrayFinalLabels

theorem clean_pos {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {j : Expr Γ ℕ} (hj : Clean s j) :
    Clean s (pos j) :=
  ((Clean.lit 8).add Clean.k).add hj

theorem clean_probe {s : ℕ} (h : 0 < s) : Clean s probe := by
  have hw : Clean s (Expr.table ℕ (pos (Expr.index (Γ := Scope.empty) ℕ))) :=
    Clean.table ℕ (clean_pos (Clean.index ℕ))
  have hd := (((Clean.scalar h).request.mul Clean.m).add hw).metric
  exact Clean.ifLE Clean.m hw Clean.m (Clean.ifLE hd (Clean.lit 0).cast (Clean.index ℕ) Clean.m)

theorem clean_scan {s : ℕ} (h : 0 < s) : Clean s scan :=
  Clean.m.foldN Clean.m (Clean.ifLE Clean.m (Clean.acc ℕ) (clean_probe h) (Clean.acc ℕ))

theorem clean_selectLabel {s : ℕ} (h : 1 < s) : Clean s selectLabel :=
  have hs := clean_scan (Nat.zero_lt_of_lt h)
  Clean.ifLE Clean.m hs (Clean.scalar h) hs

/-- The virtual answer and the selected label are shared by the three exchanges. -/
theorem clean_serve : CleanCmd serve := by
  have ht : Clean 3 timePos := (Clean.lit 8).add (Clean.scalar (by decide))
  refine CleanCmd.share (Clean.table ℕ ht) (i := 1) (by decide) fun hv ↦ ?_
  refine CleanCmd.share (clean_selectLabel (s := 3) (by decide)) (i := 2) (by decide) fun hc ↦ ?_
  have pv := clean_pos hv
  have pc := clean_pos hc
  exact (CleanCmd.store (Clean.table ℕ pc) ht).seq
    ((CleanCmd.store (Clean.table ℕ pv) pc).seq (CleanCmd.store Clean.m pv))

theorem clean_replay : CleanCmd replay := by
  have hi : Clean 3 (Expr.scalar (Γ := Scope.empty) ℕ 0) := Clean.scalar (by decide)
  have start : CleanCmd install := CleanCmd.traverse Clean.m 0 (CleanCmd.store hi (clean_pos hi))
  have init : CleanCmd setup := start.seq (CleanCmd.setN.seq CleanCmd.setN)
  exact init.seq (clean_serve.seq CleanCmd.setN).loop

open CleanCmd in
theorem clean_pack : CleanCmd pack := by
  have step : CleanCmd packOne := setN.seq (setN.seq (setN.seq setN))
  exact setN.seq (setN.seq (setN.seq step.loop))

/-- No assumption on the virtual transcript is needed for these syntactic checks. -/
theorem clean_cmd : CleanCmd cmd := clean_replay.seq clean_pack

theorem checked_cmd (basic : Watch.Basic Q) : cmd.checks Q u a :=
  clean_cmd.checked basic

end ArrayFinalLabels

namespace ArrayPolicy

theorem clean_ordered : CleanCmd ordered :=
  CleanCmd.fill (Clean.lit 8) Clean.n (Clean.scalar (by decide)) (by decide)

theorem checked_ordered (basic : Watch.Basic Q) : ordered.checks Q u a :=
  clean_ordered.checked basic

/-- The two writes preceding the branch are independent of the large program. -/
theorem clean_switchSetup :
    CleanCmd (.seq (.setN (.direct 0) (.lit cutoff)) (.setN (.direct 1) .size)) :=
  CleanCmd.setN.seq CleanCmd.setN

theorem regular_switch {c : Stmt} (hc : Regular c) : Regular (switch c) :=
  Regular.seq_assoc.mp (clean_switchSetup.regular.seq
    (Regular.branch (.natLE 0 1) hc clean_ordered.regular))

theorem regular_command {c : Stmt} (hc : Regular c) : Regular (command c) :=
  (regular_switch hc).seq ArrayFinalLabels.clean_cmd.regular

/-- Only the large branch can require further checks, in its actual starting state. -/
theorem checked_command {c : Stmt} (basic : Watch.Basic Q)
    (hc : cutoff ≤ u.k → c.checks Q u ((a.putN 0 cutoff).putN 1 u.k)) :
    (command c).checks Q u a := by
  rw [command, Stmt.checks]
  refine ⟨?_, ArrayFinalLabels.checked_cmd basic⟩
  simp only [switch, Stmt.checks, Stmt.run, Addr.get, N.eval]
  refine ⟨basic.nat .., basic.nat .., basic.branch .., fun h ↦ hc ?_, fun _ ↦ checked_ordered basic⟩
  simpa [Guard.holds, Mem.putN] using h

end ArrayPolicy
end OnlineMetricMatching.PathAllocation
