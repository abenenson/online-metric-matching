module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePriceReply
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverData
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayWeightFrame

/-!
# The first minimizing reply from the current weights

`mixed_spec` identifies the point used for all price reads, in any local scope.
`reply_spec` identifies the selected site even when several live sites tie.
`command_spec` records this site without disturbing the first reply.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayReplyCommand

open LocalArrays ArrayLayout
open ArraySites (Reads)
open scoped Classical

/-- Normalize the current weights and mix with the uniform point. -/
def mixed {Γ : Scope} (run : Fin 2) : ArrayGamePoint.Env Γ :=
  ArrayWeightFrame.env run (.mixed ArrayControls.γ)

/-- The latest reply occupies the second cell, next to the first reply. -/
def destination : Expr Scope.empty ℕ := offset actions (Expr.lit 1)

/-- Write only the latest action, leaving the first reply available for counting. -/
def command (run : Fin 2) : Stmt :=
  (ArrayGamePrice.reply (mixed run)).store 4 destination

/-- Scratch for the destination and the ordered scan, above four reserved slots. -/
def scratch (run : Fin 2) : ℕ :=
  2 * (4 + destination.address.space (ArrayGamePrice.reply (mixed run)))

/-- One bound covers the weight readers and either run's scratch. -/
def budget (k : ℕ) : ℕ := ArrayWeightFrame.budget k + ∑ r, scratch r

theorem budget_poly : RunningTime.RAM.Poly budget :=
  ArrayWeightFrame.budget_poly.add (.const _)

theorem weights_le (k : ℕ) : ArrayWeightFrame.budget k ≤ budget k := Nat.le_add_right ..

variable {Γ : Scope} {z : Γ.Val} {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  [ScanOrder X] {t : ℕ} {u : Input} {a : Mem} {b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (h : ArrayGameInput.Context u a 4 b e run G) (hb : budget u.k ≤ b)
  (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8)
  (ho : ∀ x : X, (ScanOrder.index x).val = (e.symm x).val)

variable (j : ℕ) (hw : ArrayWeightFrame.Cells G e
  ((ArraySolverData.oracle G h.nonempty).weights (ArraySolverData.eta u.k) j) a 0)

local notation "𝒪" => (ArraySolverData.oracle G h.nonempty)
local notation "η" => (ArraySolverData.eta u.k)

include h hb hr hi hw

/-- The typed cells suffice to read the mixed point at any round. -/
theorem mixed_spec :
    (mixed run).Spec u a z 4 b e run G (Planes.mix (ArraySolverData.gamma u.k)
      ((𝒪).point η j)) := by
  have bound := (weights_le _).trans hb
  have weights := ArrayWeightFrame.weights_of_cells h bound
    (ArraySolverData.positive h h.nonempty j) hw
  have control : Reads u a z 4 b ArrayControls.γ (ArraySolverData.gamma u.k) :=
    ⟨(h.controls (v := z)).γ_ok, ArrayControls.γ_eval⟩
  exact ArrayWeightFrame.env_spec h hr hi (by decide) bound weights (.mixed control)
    (ArraySolverData.mixed_valid h h.nonempty j)

include ho

/-- The site returned by the scan is exactly the oracle's action in input numbering. -/
theorem reply_spec :
    Reads u a z 4 b (ArrayGamePrice.reply (mixed run)) (e.symm ((𝒪).action η j).val).val := by
  have action : (𝒪).action η j =
      G.chooseReply h.nonempty (ArraySolverData.gamma u.k) j ((𝒪).point η j) :=
    G.solver_action h.nonempty (SolverCaps.U u.k) (GameExpansion.c G) (GameExpansion.a G) j
  rw [action]
  exact ArrayGamePrice.reply_spec ho h.nonempty _ j _ (mixed_spec h hb hr hi j hw)

/-- The latest reply is the exact ordered action. The first cell of the same slice
keeps its previous contents, independently of what was stored there. -/
theorem command_spec :
    Runs u b 3 {6} ∅ a (command run) ∧
    entry ℕ ((command run).run u a) (base u.k 6 + 1) = (e.symm ((𝒪).action η j).val).val ∧
    entry ℕ ((command run).run u a) (base u.k 6) = entry ℕ a (base u.k 6) := by
  have layout := (ArrayWeightFrame.layout_le _).trans ((weights_le _).trans hb)
  have room : scratch run ≤ b :=
    (Finset.single_le_sum (f := scratch) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ run)).trans
      ((Nat.le_add_left ..).trans hb)
  have one : 1 < W u.k := actions_le h.hk
  have dest : Reads u a () 4 b destination (base u.k actions + 1) :=
    offset_spec h.hk layout (by decide) ⟨one.le.trans (W_le layout), rfl⟩ one
  have read := reply_spec (Γ := Scope.empty) (z := ()) h hb hr hi ho j hw
  obtain ⟨safe, frame⟩ := (ArrayGamePrice.reply (mixed run)).store_spec destination
    read.ok dest.ok (by rw [dest.eval]; exact address_le layout (by decide) one) room
  rw [dest.eval, read.eval] at frame
  exact ⟨⟨safe, Effect.of_storeN frame (by decide) one⟩,
    (frame.entry_eq ℕ _).trans (Bank.same ..),
    Runs.store_away frame (Nat.lt_succ_self _).ne⟩

end OnlineMetricMatching.PathAllocation.ArrayReplyCommand
