module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePoint
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects

/-!
# Weight tables for a unit of service

The two counters select the current prefix. `initWeights_spec` and
`copyWeights_spec` describe the whole rectangle, including inactive keys.
Only typed cells matter for normalization. Use `frame` across a service call,
then `env_spec` with the mode of the next coordinate reader.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays ArrayLayout
open ArraySites (Reads)

namespace ArrayWeightFrame

variable {Γ : Scope}

/-- Number of units up to and including the current substep. -/
def rows : Expr Γ ℕ :=
  Expr.scalar ℕ rowSlot * ArrayControls.M + Expr.scalar ℕ substepSlot + Expr.lit 1

/-- Read coordinates of one of the two runs at the current prefix. -/
def env (run : Fin 2) (mode : ArrayPoint.Mode Γ) : ArrayGamePoint.Env Γ :=
  ⟨Expr.lit run.val, rows, mode⟩

/-- Physical length is independent of the point at which the game is evaluated. -/
def count (run : Fin 2) : Expr Scope.empty ℕ :=
  (env run .uniform).entries.size

/-- Enough space to evaluate either traversal with the first four slots reserved. -/
def scratch (run : Fin 2) : ℕ :=
  2 * (4 + max (Expr.fillExtra (baseE 0) (count run) (Expr.lit 1).cast fillSlot)
    (Expr.fillExtra (baseE 0) (count run) (Expr.source ℝ (baseE 1) fillSlot) fillSlot))

/-- Common bound for readers, addresses and scratch in either run. -/
def budget (k : ℕ) : ℕ := ArrayGamePoint.budget k + ∑ r, scratch r

theorem budget_poly : RunningTime.RAM.Poly budget :=
  ArrayGamePoint.budget_poly.add (.const _)

end ArrayWeightFrame

/-- Initialize the entire first real slice up to the padded length. -/
def LocalArrays.Stmt.initWeights (run : Fin 2) : Stmt :=
  Expr.fill (baseE 0) (ArrayWeightFrame.count run) (Expr.lit 1).cast 4 fillSlot

/-- Install the next weights, copying inactive cells verbatim too. -/
def LocalArrays.Stmt.copyWeights (run : Fin 2) : Stmt :=
  Expr.copySlice ℝ (baseE 0) (baseE 1) (ArrayWeightFrame.count run) 4 fillSlot

namespace ArrayWeightFrame

variable {Γ : Scope} {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a a' : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e
local notation "D" => GameSlots.entryWidth G V
local notation "T" => GameSlots.entries G e V

/-- Contents of the occupied keys of a real table, without constraints on padding. -/
def Cells {k : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
    (e : Fin (Fintype.card X) ≃ X) (w : Updates.Point G.I) (a : Mem) (l : ℕ) : Prop :=
  ∀ j i, entry ℝ a (base k l + (GameSlots.entries G e (VertexSlots.slots G.H e)).key
    ⟨j, i⟩) = w j i

variable {w p : Updates.Point G.I} {mode : ArrayPoint.Mode Γ}
  {c : ℕ} {N R : Finset ℕ}

theorem point_le (k : ℕ) : ArrayGamePoint.budget k ≤ budget k := Nat.le_add_right ..

theorem layout_le (k : ℕ) : ArrayLayout.budget k ≤ budget k :=
  (ArrayGamePoint.layout_le k).trans (point_le k)

theorem scratch_le (k : ℕ) (r : Fin 2) : scratch r ≤ budget k :=
  (Finset.single_le_sum (f := scratch) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans
    (Nat.le_add_left ..)

variable (h : ArrayGameInput.Context u a s b e run G)
  (h₄ : ArrayGameInput.Context u a 4 b e run G)
  (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8)

include h

theorem run_spec : Reads u a z s b (Expr.lit run.val) run.val :=
  ⟨run.isLt.le.trans ((show 2 ≤ 400 by decide).trans (h.controls (v := z)).literal_le), rfl⟩

include hr hi in
/-- Reassemble the successor of the unit index from the two named scalars. -/
theorem rows_spec (hs : 2 ≤ s) : Reads u a z s b rows (t+1) := by
  have v := h.controls (v := z)
  have one := h.hk.trans v.size_le
  have row := hr.trans_le ((h.row_lt (Fin.last t)).le.trans
    (h.rows.trans (h.copies.trans v.size_le)))
  have sub := hi.trans_le ((Nat.mod_lt _ (Nat.pow_pos h.hk)).le.trans v.M_le)
  refine ⟨⟨⟨⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) hs, v.M_ok, row, v.M_le⟩,
    hs, sub⟩, one, one⟩, ?_⟩
  change a.nat 0 * u.k^8 + a.nat 2 + 1 = t + 1
  rw [hr, hi, Nat.div_add_mod']

/-- The complete rectangle, including all gaps in the physical indexing, fits. -/
theorem size_le : (T).size ≤ W u.k := (ArrayCounts.bounds h).product

/-- Turn typed real cells into a readable weight table. -/
theorem weights_of_cells (hb : budget u.k ≤ b) (pos : ∀ j i, 0 < w j i)
    (cells : Cells G e w a 0) :
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a (base u.k 0) D b := by
  have layout := (layout_le _).trans hb
  have stride : D ≤ W u.k := (ArrayCounts.bounds h).stride
  refine ⟨GameSlots.fiber_le G e V, stride.trans (W_le layout), ?_, pos, cells⟩
  have end_le : base u.k 0 + (GameSlots.blocks G V).size * D ≤ base u.k 16 :=
    (Nat.add_le_add_left (size_le h) _).trans (before (by decide))
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 end_le) (show 1 ≤ 100 by decide)).trans layout

include hr hi in
/-- Package the point and its actual mode for all coordinate readers. -/
theorem env_spec (hs : 2 ≤ s) (hb : budget u.k ≤ b)
    (hw : ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a (base u.k 0) D b)
    (hm : ArrayPoint.Mode.Spec (GameSlots.blocks G V) (GameSlots.fiber G e V) w u a z s b mode p)
    (hp : Updates.IsPoint p) :
    (env run mode).Spec u a z s b e run G p :=
  ⟨h, (point_le _).trans hb, run_spec h, rows_spec h hr hi hs, hp, w, hw, hm⟩

/-- Marks and pooled inventory are the only table data used by the game context. -/
theorem context_frame (f : Effect u.k c N R a a') (hn : 2 ∉ N) :
    ArrayGameInput.Context u a' s b e run G := by
  apply h.frame
  · exact fun j hj ↦ f.tableN 2 (by decide) hn j (hj.trans_le (vector_le h.raw.sites_le))
  · intro _ j hj
    exact f.passR j (hj.trans_lt ((h.row_lt (Fin.last t)).trans_le (h.rows.trans h.copies)))

omit h in
include hr hi in
/-- A command with workspace starting at slot two retains both counters. -/
theorem indices_frame (f : Effect u.k c N R a a') (hc : 2 ≤ c) :
    a'.nat 0 = t / u.k^8 ∧ a'.nat 2 = t % u.k^8 :=
  ⟨(f.namedN 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hc)).trans hr,
    (f.namedN 1 hc).trans hi⟩

/-- No changes to the first real slice means every occupied key still agrees. -/
theorem weights_frame (f : Effect u.k c N R a a') (hR : 0 ∉ R)
    (hw : ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a (base u.k 0) D b) :
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a' (base u.k 0) D b :=
  ⟨hw.width, hw.stride, hw.room, hw.pos, fun j i ↦
    (f.tableR 0 (by decide) hR _ (((T).bounded ⟨j, i⟩).trans_le (size_le h))).trans (hw.entry j i)⟩

include hr hi in
/-- Carry the game, unit index and weights through a call. Mode expressions
can be chosen afresh in the resulting memory. -/
theorem frame (f : Effect u.k c N R a a') (hc : 2 ≤ c) (hn : 2 ∉ N) (hR : 0 ∉ R)
    (hw : ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a (base u.k 0) D b) :
    ArrayGameInput.Context u a' s b e run G ∧ a'.nat 0 = t / u.k^8 ∧ a'.nat 2 = t % u.k^8 ∧
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w a' (base u.k 0) D b := by
  obtain ⟨r, i⟩ := indices_frame hr hi f hc
  exact ⟨context_frame h f hn, r, i, weights_frame h f hR hw⟩

include hr hi in
/-- The length can be read before either table has been initialized. -/
theorem count_spec (hs : 2 ≤ s) (hb : budget u.k ≤ b) :
    Reads u a () s b (count run) (T).size :=
  ((env run (.uniform : ArrayPoint.Mode Scope.empty)).entries_spec (z := ()) h
    ((point_le _).trans hb) (run_spec h) (rows_spec h hr hi hs)).size

omit h
variable (hb : budget u.k ≤ b)
include h₄ hr hi hb

/-- All addresses receive one, even when no typed coordinate occupies the cell.
The postcondition also makes the table immediately usable by point readers. -/
theorem initWeights_spec :
    Runs u b 3 ∅ {0} a (Stmt.initWeights run) ∧
    LocalArrays.Slice ((Stmt.initWeights run).run u a) (base u.k 0) (T).size
      (fun _ ↦ (1 : ℝ)) ∧
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) (fun _ _ ↦ 1)
      ((Stmt.initWeights run).run u a) (base u.k 0) D b := by
  have one := h₄.hk.trans (h₄.controls (Γ := Scope.empty) (v := ())).size_le
  have room := (scratch_le _ run).trans hb
  obtain ⟨safe, post⟩ := ArrayLayout.fill_spec (s := 4) (F := fun _ ↦ (1 : ℝ)) h₄.hk
    ((layout_le _).trans hb) 0 (count run) (Expr.lit 1).cast (by decide) (by decide)
    (count_spec h₄ hr hi (by decide) hb) (size_le h₄)
    ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_left ..) 4)).trans room)
    (fun _ _ _ _ ↦ ⟨⟨one, trivial⟩, Nat.cast_one⟩)
  have runs := Runs.of_fillR safe post (size_le h₄) (by decide)
  exact ⟨runs, post.written, weights_of_cells (context_frame h₄ runs.effect (by simp)) hb
    (fun _ _ ↦ zero_lt_one) (fun j i ↦ post.written _ ((T).bounded ⟨j, i⟩))⟩

/-- The complete new slice equals the old second slice, including arbitrary padding. -/
theorem copyWeights_spec :
    Runs u b 3 ∅ {0} a (Stmt.copyWeights run) ∧
    LocalArrays.Slice ((Stmt.copyWeights run).run u a) (base u.k 0) (T).size
      (fun j ↦ entry ℝ a (base u.k 1 + j)) := by
  have room := (scratch_le _ run).trans hb
  obtain ⟨safe, post⟩ := ArrayLayout.copy_spec (s := 4) (dst := 0) (src := 1)
    (F := fun j ↦ entry ℝ a (base u.k 1 + j)) h₄.hk ((layout_le _).trans hb) (count run)
    (by decide) (by decide) (by decide) (by decide)
    (count_spec h₄ hr hi (by decide) hb) (size_le h₄) (fun _ _ ↦ rfl)
    ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_right ..) 4)).trans room)
  exact ⟨Runs.of_fillR safe post (size_le h₄) (by decide), post.written⟩

/-- Copying typed values requires no positivity or knowledge of the padding. -/
theorem copyWeights_cells (cells : Cells G e w a 1) :
    Runs u b 3 ∅ {0} a (Stmt.copyWeights run) ∧
    Cells G e w ((Stmt.copyWeights run).run u a) 0 := by
  obtain ⟨runs, written⟩ := copyWeights_spec h₄ hr hi hb
  exact ⟨runs, fun j i ↦ (written _ ((T).bounded ⟨j, i⟩)).trans (cells j i)⟩

/-- Install positive updates supplied only at typed keys. -/
theorem copyWeights_weights (pos : ∀ j i, 0 < w j i) (cells : Cells G e w a 1) :
    Runs u b 3 ∅ {0} a (Stmt.copyWeights run) ∧
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) w
      ((Stmt.copyWeights run).run u a) (base u.k 0) D b := by
  obtain ⟨runs, copied⟩ := copyWeights_cells h₄ hr hi hb cells
  exact ⟨runs, weights_of_cells (context_frame h₄ runs.effect (by simp)) hb pos copied⟩

end ArrayWeightFrame
end OnlineMetricMatching.PathAllocation
