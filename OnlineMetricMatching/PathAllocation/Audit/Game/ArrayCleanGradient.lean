module

public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanAtom
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExprControls
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPointPrice
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanSolver
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayGradient
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayWeightFill

/-!
# Code certificates for the rounded gradient and the weight update

`ArrayCleanGradient.PacketClean` applies in the scope of the atom index, at the
current point, a coordinate probe and the uniform point. From this one reader
contract, `ArrayCleanGradient.fields` supplies all three solver expressions.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays
open ArrayGradient (PacketFn)
open ArrayGamePoint (Env)
open ArrayLayout (rowSlot substepSlot fillSlot)

/-- A packet reader preserves the certificates of the point, reply and atom key. -/
def ArrayCleanGradient.PacketClean (F : PacketFn) (s : ℕ) : Prop :=
  ∀ {Γ : Scope} [ScopeHeight Γ] {E : Env Γ} {y d : Expr Γ ℕ},
    E.Clean s → Clean s y → Clean s d → ArrayAtom.Packet.Clean s (F E y d)

open ArrayCleanGradient (PacketClean)

namespace LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {E : Env Γ} {F : PacketFn}
  {y l i d : Expr Γ ℕ} {w : Expr Γ ℝ}

/-- Both the atom count and the test at any certified key are clean. -/
theorem gradient_atoms (h : E.Clean s) : (ArrayGradient.atoms E).Clean s :=
  atoms h.run.support_verts h.run.support_edges h.rows.offer_code
    (counts := ArrayCounts.counts E.run E.rows) (fun hj ↦ counts_counts h.run h.rows hj)
    h.rows siteCount gameInput_m

/-- Changing the mode preserves the two inputs shared by all three reads. -/
theorem gradient_summand (hp : PacketClean F s) (h : E.Clean s) (hy : Clean s y)
    (hl : Clean s l) (hi : Clean s i) (hd : Clean s d) :
    Clean s (ArrayGradient.summand F E y l i d) :=
  atom_weighted controls_U.controls_n (hp h hy hd)
    (hp (E := { E with mode := .probe l i }) ⟨h.run, h.rows, .probe hl hi⟩ hy hd)
    (hp (E := { E with mode := .uniform }) ⟨h.run, h.rows, .uniform⟩ hy hd)

/-- Lift the point and coordinate under the atom sum before applying the packet rule. -/
theorem gradient_gridInput (hp : PacketClean F s) (h : E.Clean s) (hy : Clean s y)
    (hl : Clean s l) (hi : Clean s i) : Clean s (ArrayGradient.gridInput F E y l i) :=
  ((reward_lit 1).subR controls_γ).mulR ((gradient_atoms h).total (gradient_atoms h.outer)
    (gradient_summand hp h.outer hy.outer hl.outer hi.outer idx))

/-- Round the coordinate with the solver's fixed magnitude and denominator. -/
theorem gradient (hp : PacketClean F s) (h : E.Clean s) (hy : Clean s y)
    (hl : Clean s l) (hi : Clean s i) : Clean s (ArrayGradient.gradient F E y l i) :=
  reward_roundUp controls_U.controls_mag controls_U.controls_D
    (gradient_gridInput hp h hy hl hi)

/-- The update takes the previous weight as a certified real expression. -/
theorem gradient_nextWeight (hp : PacketClean F s) (h : E.Clean s) (hy : Clean s y)
    (hl : Clean s l) (hi : Clean s i) (hw : Clean s w) :
    Clean s (ArrayGradient.nextWeight F E y l i w) :=
  hw.mulR ((reward_lit 1).addR (controls_η.mulR (gradient hp h hy hl hi)))

/-- Both counters lie below scratch once the substep slot does. -/
theorem weightFrame_rows (hs : substepSlot < s) : Clean s (ArrayWeightFrame.rows (Γ := Γ)) :=
  (((scalar (i := rowSlot) (Nat.lt_trans (by decide) hs)).mul controls_M).add
    (scalar hs)).add (lit 1)

/-- Form the current prefix in any certified mode. -/
theorem weightFrame_env (run : Fin 2) (hs : substepSlot < s) {mode : ArrayPoint.Mode Γ}
    (hm : mode.Clean s) : (ArrayWeightFrame.env run mode).Clean s :=
  ⟨lit run.val, weightFrame_rows hs, hm⟩

/-- The physical length uses the uniform point. -/
theorem weightFrame_count (run : Fin 2) (hs : substepSlot < s) :
    Clean s (ArrayWeightFrame.count run) :=
  (weightFrame_env (Γ := Scope.empty) run hs .uniform).entries.size

/-- The reply and weight update read the same mixed point. -/
theorem replyCommand_mixed (run : Fin 2) (hs : substepSlot < s) :
    (ArrayReplyCommand.mixed (Γ := Γ) run).Clean s :=
  weightFrame_env run hs (.mixed controls_γ)

/-- Include the inactive branch and both table reads in the active branch. -/
theorem weightFill_value (hp : PacketClean F s) (run : Fin 2) (hs : fillSlot < s) :
    Clean s (ArrayWeightFill.value F run) := by
  have h := replyCommand_mixed (Γ := Scope.empty) run (s := s) (Nat.lt_trans (by decide) hs)
  have hd := scalar (Γ := Scope.empty) hs
  have hv := h.run.support_verts
  exact (h.entries.active hd).ifLE (lit 0) (lit 1).cast
    (gradient_nextWeight hp h (lookup ℕ 6 (lit 1)) (blockOf hv siteCount gameInput_m hd)
      (coordOf hv siteCount gameInput_m hd) (lookup ℝ 0 hd))

end LocalArrays.Clean

/-- Certify the length, minimizing reply and weight value for either run. -/
theorem ArrayCleanGradient.fields (hp : PacketClean ArrayPacket.packet 4) (run : Fin 2) :
    ArrayCleanSolver.Fields run where
  count := Clean.weightFrame_count run (by decide)
  reply := (Clean.replyCommand_mixed (Γ := Scope.empty) run (s := 4) (by decide)).reply
  value := Clean.weightFill_value hp run (by decide)

end OnlineMetricMatching.PathAllocation
