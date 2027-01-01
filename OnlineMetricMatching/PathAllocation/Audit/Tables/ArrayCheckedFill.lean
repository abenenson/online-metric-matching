module

public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayWatch
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayTableHeightsCore
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayWeightFrame

/-!
# Checked real table fills

`store_spec` separates the scratch computations from the final indirect write.
`fill_spec` checks this write at each prefix of the traversal. Both weight
commands cover the full physical rectangle, including its unused keys.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Watch

open LocalArrays ArrayLayout
open ArraySites (Reads)

variable {Q : ScalarChecks} {u : Input} {a : Mem} {s b n : ℕ}

/-- Any real instruction producing this value passes the policy. -/
def Accepts (Q : ScalarChecks) (x : ℝ) : Prop :=
  ∀ (u : Input) (m : Mem) (d : Addr) (e : R), e.eval u m = x → Q.real u m d e

/-- Running the expression at any scratch frontier passes the policy. -/
def Tests (Q : ScalarChecks) (u : Input) {α : Type} [Bank α] (x : Expr Scope.empty α) : Prop :=
  ∀ m t, (x.code () t).checks Q u m

theorem accepts_free (x : ℝ) : Accepts free x :=
  fun _ _ _ _ _ ↦ trivial

theorem tests_free {α : Type} [Bank α] (u : Input) (x : Expr Scope.empty α) : Tests free u x :=
  fun _ _ ↦ free_checks ..

/-- The table policy needs only a representation of the value being stored. -/
theorem accepts_tables {L : ℕ} {x : ℝ} (h : Fits L x) : Accepts (Heights.tables L) x :=
  fun _ _ _ _ eq _ ↦ eq.symm ▸ h

/-- Both scratch expressions start from the same logical input. The final
instruction reads the second result after both evaluations have finished. -/
theorem store_spec (value : Expr Scope.empty ℝ) (index : Expr Scope.empty ℕ)
    (hv : value.ok u a () s b) (hi : index.ok u a () s b)
    (addr : 2 * index.eval u a () + 1 ≤ b) (room : 2 * (s + index.address.space value) ≤ b)
    (ta : Tests Q u index.address) (tv : Tests Q u value)
    (checked : Accepts Q (value.eval u a ())) :
    (value.store s index).Safe u b a ∧
      Frame s (s + index.address.space value + 1)
        (Bank.put a (2 * index.eval u a () + 1) (value.eval u a ()))
        ((value.store s index).run u a) ∧
      (value.store s index).checks Q u a := by
  obtain ⟨safe, frame⟩ := value.store_spec index hv hi addr room
  refine ⟨safe, frame, ?_⟩
  have ready : Ready (Γ := Scope.empty) a () s () s a :=
    ⟨le_rfl, ⟨s, Frame.refl s s a⟩, trivial⟩
  obtain ⟨_, _, _, val⟩ := index.address.pair_spec value ready ⟨hi, addr⟩ hv le_rfl room
  rw [Expr.store, Stmt.checks]
  refine ⟨?_, checked u ((index.address.pair value () s).run u a)
    (.indirect (2*s)) (.read (.direct (2*(s+1)))) val⟩
  exact ⟨ta a s, tv ((index.address.code () s).run u a) (s+1)⟩

/-- A checked traversal of the physical slice. The value may depend on the
prefix already written. For an empty slice only the count runs. -/
theorem fill_spec {F : ℕ → ℝ} (hk : 1 ≤ u.k) (hb : ArrayLayout.budget u.k ≤ b)
    (i : ℕ) (count : Expr Scope.empty ℕ) (value : Expr Scope.empty ℝ)
    (hi : i < 16) (hs : fillSlot < s)
    (hc : Reads u a () s b count n) (hn : n ≤ W u.k)
    (room : 2 * (s + Expr.fillExtra (baseE i) count value fillSlot) ≤ b)
    (step : ∀ j < n, ∀ m, FillPost s fillSlot (base u.k i) j F a m →
      Reads u m () s b value (F j))
    (basic : Basic Q) (tc : Tests Q u count)
    (ta : Tests Q u ((baseE i).offset fillSlot).address) (tv : Tests Q u value)
    (checked : ∀ j < n, Accepts Q (F j)) :
    (Expr.fill (baseE i) count value s fillSlot).Safe u b a ∧
      FillPost s fillSlot (base u.k i) n F a
        ((Expr.fill (baseE i) count value s fillSlot).run u a) ∧
      (Expr.fill (baseE i) count value s fillSlot).checks Q u a := by
  unfold Expr.fillExtra at room
  have len := hn.trans (W_le hb)
  let body := value.store s ((baseE i).offset fillSlot)
  obtain ⟨safe, audit, post, _⟩ := traverse_spec (body := body) basic count (tc a s) hs
    hc.ok (hc.eval.trans_le len) (by omega) (fun j m ↦ FillPost s fillSlot (base u.k i) j F a m)
    (fun _ h ↦ FillPost.init h) (by
      intro j hj m idx p
      have lt := hj.trans_eq hc.eval
      have hv := step j lt m p
      have start : Reads u m (Γ := Scope.empty) () s b (baseE i) (base u.k i) :=
        baseE_spec hk hb hi
      have off := Expr.offset_spec (computes start) hs idx (lt.le.trans len)
      obtain ⟨ok, frame, tests⟩ := store_spec value ((baseE i).offset fillSlot) hv.ok off.2
        (by rw [off.1]; exact address_le hb hi (lt.trans_le hn)) (by omega) ta tv
        (by rw [hv.eval]; exact checked j lt)
      rw [off.1, hv.eval] at frame
      exact ⟨ok, tests, p.advance hs frame⟩)
  rw [hc.eval] at post
  exact ⟨safe, post, audit⟩

open ArrayWeightFrame (count_spec size_le scratch_le layout_le context_frame weights_of_cells)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (h₄ : ArrayGameInput.Context u a 4 b e run G)
  (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8)
  (hb : ArrayWeightFrame.budget u.k ≤ b) (basic : Basic Q)
  (tc : Tests Q u (ArrayWeightFrame.count run))
  (ta : Tests Q u ((baseE 0).offset fillSlot).address)

local notation "V" => VertexSlots.slots G.H e
local notation "T" => GameSlots.entries G e V

include h₄ hr hi hb basic tc ta

/-- Initialization checks the write of one at every padded index and supplies
the positive weights expected by the point readers. -/
theorem initWeights_spec (tv : Tests Q u (Expr.lit 1).cast) (checked : Accepts Q 1) :
    Spec Q u b 3 ∅ {0} a (Stmt.initWeights run) ∧
    LocalArrays.Slice ((Stmt.initWeights run).run u a) (base u.k 0) (T).size
      (fun _ ↦ (1 : ℝ)) ∧
    ArrayPoint.Weights (GameSlots.blocks G V) (GameSlots.fiber G e V) (fun _ _ ↦ 1)
      ((Stmt.initWeights run).run u a) (base u.k 0) (GameSlots.entryWidth G V) b := by
  have one := h₄.hk.trans (h₄.controls (Γ := Scope.empty) (v := ())).size_le
  have room := (scratch_le _ run).trans hb
  obtain ⟨safe, post, audit⟩ := fill_spec (s := 4) (F := fun _ ↦ (1 : ℝ)) h₄.hk
    ((layout_le _).trans hb) 0 (ArrayWeightFrame.count run) (Expr.lit 1).cast
    (by decide) (by decide)
    (count_spec h₄ hr hi (by decide) hb) (size_le h₄)
    ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_left ..) 4)).trans room)
    (fun _ _ _ _ ↦ ⟨⟨one, trivial⟩, Nat.cast_one⟩) basic tc ta tv (fun _ _ ↦ checked)
  have runs := Runs.of_fillR safe post (size_le h₄) (by decide)
  exact ⟨⟨runs, audit⟩, post.written, weights_of_cells (context_frame h₄ runs.effect (by simp))
    hb (fun _ _ ↦ zero_lt_one) (fun j i ↦ post.written _ ((T).bounded ⟨j, i⟩))⟩

/-- The new weights include every source cell, so the check covers padding
as well as typed keys. The source is read in the original memory. -/
theorem copyWeights_spec (tv : Tests Q u (Expr.source ℝ (baseE 1) fillSlot))
    (checked : ∀ j < (T).size, Accepts Q (entry ℝ a (base u.k 1 + j))) :
    Spec Q u b 3 ∅ {0} a (Stmt.copyWeights run) ∧
    LocalArrays.Slice ((Stmt.copyWeights run).run u a) (base u.k 0) (T).size
      (fun j ↦ entry ℝ a (base u.k 1 + j)) := by
  have room := (scratch_le _ run).trans hb
  have layout := (layout_le _).trans hb
  have len := size_le h₄
  have source : LocalArrays.Slice a (base u.k 1) (T).size
      (fun j ↦ entry ℝ a (base u.k 1 + j)) := fun _ _ ↦ rfl
  obtain ⟨safe, post, audit⟩ := fill_spec (s := 4) (F := fun j ↦ entry ℝ a (base u.k 1 + j))
    h₄.hk layout 0 (ArrayWeightFrame.count run) (Expr.source ℝ (baseE 1) fillSlot)
    (by decide) (by decide)
    (count_spec h₄ hr hi (by decide) hb) len
    ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_right ..) 4)).trans room)
    (fun j hj _ p ↦ lookup_during_fill (j := j) (F := fun q ↦ entry ℝ a (base u.k 1 + q))
      h₄.hk layout (by decide)
      (scalar_spec (by decide) p.index) hj len source p (by decide) (hj.le.trans len))
    basic tc ta tv checked
  exact ⟨⟨Runs.of_fillR safe post len (by decide), audit⟩, post.written⟩

end OnlineMetricMatching.PathAllocation.Watch
