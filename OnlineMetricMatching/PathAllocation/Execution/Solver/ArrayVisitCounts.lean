module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayTicks
public import OnlineMetricMatching.PathAllocation.Service.ConcreteEngine
import Mathlib.Data.Nat.Count

/-!
# From recorded actions to integer service

`init_spec` and `update_spec` maintain `Counts` for an arbitrary sequence of live
actions. Only the first and latest site numbers and one counter per live site
are needed. `emit_spec` turns the completed counts into the oracle's service at
every site, including the zero entries outside the live set.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayVisitCounts

open LocalArrays ArrayLayout
open LocalArrays.Expr (lit scalar idx ifLE)
open ArraySites (Reads siteCount)
open SolverSettings (T)
open SolverCaps (U)
open scoped Classical

variable {X : Type} [Fintype X] {S : Finset X}
  {u : Input} {a m : Mem} {e : Fin (Fintype.card X) ≃ X} {j b : ℕ}

/-- The live counters after rounds `0, …, j-1`. The first action is meaningful
only after the first round. The latest action can be overwritten by selection. -/
structure Counts (u : Input) (a : Mem) (e : Fin (Fintype.card X) ≃ X)
    (act : ℕ → ↥S) (j : ℕ) : Prop where
  count : ∀ y : ↥S, entry ℕ a (base u.k 5 + (e.symm y.val).val) = ArrayTicks.visits j act y
  first : 0 < j → entry ℕ a (base u.k 6 + 0) = (e.symm (act 0).val).val

/-- Reset the vector, including dead entries, without reading old counters. -/
def init : Stmt := Expr.fill (baseE 5) siteCount (lit 0) 4 fillSlot

/-- Site number supplied by the action selector. -/
def latest : Expr Scope.empty ℕ := lookup ℕ 6 (lit 1)

/-- The new first entry, retaining the original choice after round zero. -/
def firstSite : Expr Scope.empty ℕ :=
  ifLE (scalar ℕ roundSlot) (lit 0) latest (lookup ℕ 6 (lit 0))

/-- The new count at the chosen site. -/
def increment : Expr Scope.empty ℕ := (lookup ℕ 5 latest).succ

/-- Save the first action on round zero and increment only the chosen counter. -/
def update : Stmt :=
  .seq (firstSite.store 4 (offset 6 (lit 0))) (increment.store 4 (offset 5 latest))

/-- Read the live mask from the pooled totals and the frequencies from slice five. -/
def inputs : ArrayTicks.Inputs Scope.empty where
  sites := siteCount
  grid := ArrayControls.G
  rounds := ArrayControls.T ArrayControls.U
  first := lookup ℕ 6 (lit 0)
  live := ArrayGameInput.live idx
  count := lookup ℕ 5 idx

/-- Service at the site currently visited by the fill loop. -/
def value : Expr Scope.empty ℕ := ArrayTicks.service inputs (scalar ℕ fillSlot)

/-- Fill the service vector by scanning the recorded replies on the fixed grid. -/
def emit : Stmt := Expr.fill (baseE 3) siteCount value 4 fillSlot

/-- Scratch bound for resetting the counters. -/
def initSpace := 2 * (4 + Expr.fillExtra (baseE 5) siteCount (lit 0) fillSlot)

/-- Scratch bound for recording the first site. -/
def firstSpace := 2 * (4 + (offset 6 (lit 0)).address.space firstSite)

/-- Scratch bound for incrementing one visit. -/
def incSpace := 2 * (4 + (offset 5 latest).address.space increment)

/-- Scratch bound for emitting the integer service. -/
def emitSpace := 2 * (4 + Expr.fillExtra (baseE 3) siteCount value fillSlot)

/-- Table addresses and the fixed scratch requirements of all three commands.
The game context separately covers the controls and enumeration. -/
def budget (k : ℕ) :=
  ArrayLayout.budget k + initSpace + firstSpace + incSpace + emitSpace

theorem budget_poly : RunningTime.RAM.Poly budget := by
  exact .add (.add (.add (.add ArrayLayout.budget_poly (.const _)) (.const _))
    (.const _)) (.const _)

private theorem space_le {k : ℕ} (hb : budget k ≤ b) :
    ArrayLayout.budget k ≤ b ∧ initSpace ≤ b ∧ firstSpace ≤ b ∧ incSpace ≤ b ∧
      emitSpace ≤ b := by
  unfold budget at hb
  omega

/-- Commands preserving both tables can reuse arbitrary scalar workspace. -/
theorem Counts.through {act : ℕ → ↥S} {c : ℕ} {N R : Finset ℕ}
    (h : Counts u a e act j) (f : Effect u.k c N R a m) (h5 : 5 ∉ N) (h6 : 6 ∉ N)
    (sites_le : Fintype.card X ≤ u.k) : Counts u m e act j := by
  have hv := vector_le sites_le
  have pos := Nat.zero_lt_of_lt ((e.symm (act 0).val).isLt.trans_le hv)
  exact ⟨fun y ↦ (f.tableN 5 (by decide) h5 _ ((e.symm y.val).isLt.trans_le hv)).trans
    (h.count y), fun hj ↦ (f.tableN 6 (by decide) h6 0 pos).trans (h.first hj)⟩

omit [Fintype X] in
private theorem visits_succ (act : ℕ → ↥S) (y : ↥S) (j : ℕ) :
    ArrayTicks.visits (j+1) act y =
      ArrayTicks.visits j act y + if act j = y then 1 else 0 := by
  simp only [ArrayTicks.visits, ← Nat.count_eq_card_filter_range, Nat.count_succ]

private theorem store {i l v : ℕ} {x q : Expr Scope.empty ℕ}
    (hi : i < 16) (hl : l < W u.k) (hb : ArrayLayout.budget u.k ≤ b)
    (hx : Reads u a () 4 b x v) (hq : Reads u a () 4 b q (base u.k i + l))
    (room : 2 * (4 + q.address.space x) ≤ b) :
    Runs u b 3 {i} ∅ a (x.store 4 q) ∧
    entry ℕ ((x.store 4 q).run u a) (base u.k i + l) = v ∧
    ∀ r, r ≠ base u.k i + l → entry ℕ ((x.store 4 q).run u a) r = entry ℕ a r := by
  obtain ⟨safe, f⟩ := x.store_spec q hx.ok hq.ok
    (by rw [hq.eval]; exact address_le hb hi hl) room
  rw [hx.eval, hq.eval] at f
  exact ⟨⟨safe, Effect.of_storeN f (by decide) hl⟩,
    (f.entry_eq ℕ _).trans (Bank.same ..), fun _ ne ↦ Runs.store_away (α := ℕ) f ne⟩

variable [Nonempty X] [MetricSpace X] {t : ℕ} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (h : ArrayGameInput.Context u a 4 b e run G) (hb : budget u.k ≤ b)

include h hb

/-- A reset establishes the empty history for every possible sequence. -/
theorem init_spec (act : ℕ → ↥G.S) :
    Runs u b 3 {5} ∅ a init ∧ Counts u (init.run u a) e act 0 := by
  obtain ⟨layout, room, _⟩ := space_le hb
  have size := vector_le h.raw.sites_le
  obtain ⟨safe, post⟩ := fill_spec (s := 4) (F := fun _ ↦ 0) h.hk layout 5 siteCount (lit 0)
    (by decide) (by decide) h.raw.count size room (fun _ _ _ _ ↦ ⟨Nat.zero_le _, rfl⟩)
  refine ⟨Runs.of_fillN safe post size (by decide), fun y ↦ ?_, by simp⟩
  simpa [init, ArrayTicks.visits] using post.written _ (e.symm y.val).isLt

private theorem save_spec {act : ℕ → ↥G.S} (hc : Counts u a e act j)
    (round : a.nat (2 * roundSlot) = j)
    (chosen : entry ℕ a (base u.k 6 + 1) = (e.symm (act j).val).val) :
    let p := firstSite.store 4 (offset 6 (lit 0))
    Runs u b 3 {6} ∅ a p ∧
      entry ℕ (p.run u a) (base u.k 6 + 0) = (e.symm (act 0).val).val ∧
      entry ℕ (p.run u a) (base u.k 6 + 1) = (e.symm (act j).val).val := by
  obtain ⟨layout, _, room, _⟩ := space_le hb
  have hz : Reads u a (Γ := Scope.empty) () 4 b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have ho : Reads u a (Γ := Scope.empty) () 4 b (lit 1) 1 :=
    ⟨h.hk.trans (h.controls (Γ := Scope.empty) (v := ())).size_le, rfl⟩
  have two := actions_le h.hk
  have pos := Nat.zero_lt_of_lt two
  have q := offset_spec h.hk layout (i := 6) (by decide) hz pos
  have old := lookup_spec h.hk layout ℕ (i := 6) (by decide) hz pos
  have cur := lookup_spec h.hk layout ℕ (i := 6) (by decide) ho two
  have read : Reads u a () 4 b firstSite (e.symm (act 0).val).val := by
    refine ⟨⟨show roundSlot < 4 by decide, hz.ok, fun _ ↦ cur.ok, fun _ ↦ old.ok⟩, ?_⟩
    change (if a.nat (2 * roundSlot) ≤ 0 then entry ℕ a (base u.k 6 + 1)
      else entry ℕ a (base u.k 6 + 0)) = _
    rw [round, chosen]
    split
    · rw [show j = 0 by omega]
    exact hc.first (by omega)
  obtain ⟨safe, first, away⟩ := store (i := 6) (l := 0) (by decide) pos
    layout read q room
  exact ⟨safe, first, (away _ (by omega)).trans chosen⟩

/-- Selection has written the latest action. Keep that entry for the gradient
calculation, even on the first round. -/
theorem update_spec {act : ℕ → ↥G.S} (hc : Counts u a e act j)
    (round : a.nat (2 * roundSlot) = j)
    (chosen : entry ℕ a (base u.k 6 + 1) = (e.symm (act j).val).val) :
    Runs u b 3 {5, 6} ∅ a update ∧ Counts u (update.run u a) e act (j+1) ∧
    entry ℕ (update.run u a) (base u.k 6 + 1) = (e.symm (act j).val).val := by
  obtain ⟨layout, _, _, room, _⟩ := space_le hb
  obtain ⟨saved, first, cur⟩ := save_spec h hb hc round chosen
  let m := (firstSite.store 4 (offset 6 (lit 0))).run u a
  have size := vector_le h.raw.sites_le
  have fit := (e.symm (act j).val).isLt.trans_le size
  have one : Reads u m (Γ := Scope.empty) () 4 b (lit 1) 1 :=
    ⟨h.hk.trans (h.controls (Γ := Scope.empty) (v := ())).size_le, rfl⟩
  have sel : Reads u m () 4 b latest (e.symm (act j).val).val :=
    let r := lookup_spec h.hk layout ℕ (i := 6) (by decide) one (actions_le h.hk)
    ⟨r.ok, r.eval.trans cur⟩
  have q := offset_spec h.hk layout (i := 5) (by decide) sel fit
  have prior (y : ↥G.S) : entry ℕ m (base u.k 5 + (e.symm y.val).val) =
      ArrayTicks.visits j act y :=
    (saved.effect.tableN 5 (by decide) (by decide) _ ((e.symm y.val).isLt.trans_le size)).trans
      (hc.count y)
  have old := lookup_spec h.hk layout ℕ (i := 5) (by decide) sel fit
  have inc : Reads u m () 4 b increment (ArrayTicks.visits j act (act j) + 1) :=
    ⟨⟨old.ok, trivial⟩, congrArg Nat.succ (old.eval.trans (prior _))⟩
  obtain ⟨step, wrote, away⟩ := store (i := 5) (by decide) fit layout inc q room
  have keep := step.effect.tableN 6 (by decide) (by decide)
  unfold update
  rw [Stmt.run]
  refine ⟨(saved.seq step).weaken le_rfl (by decide) (by decide),
    ⟨?_, fun _ ↦ (keep 0 (by have := actions_le h.hk; omega)).trans first⟩,
    (keep 1 (actions_le h.hk)).trans cur⟩
  intro y
  rw [visits_succ]
  split
  · subst y
    exact wrote
  · refine (away _ ?_).trans (prior y)
    intro eq
    exact ‹act j ≠ y› (Subtype.ext (e.symm.injective (Fin.ext (Nat.add_left_cancel eq)))).symm

private theorem represents {act : ℕ → ↥G.S} (hc : Counts u a e act (T (U u.k))) :
    ArrayTicks.Represents inputs u a () 4 b e (u.k ^ 24) (T (U u.k)) act := by
  have layout := (space_le hb).1
  have c := h.controls (Γ := Scope.empty) (v := ())
  have zero : Reads u a (Γ := Scope.empty) () 4 b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have read := lookup_spec h.hk layout ℕ (i := 6) (by decide) zero
    ((by decide : 0 < 2).trans_le (actions_le h.hk))
  refine ⟨h.raw.count, ⟨c.G_ok, rfl⟩, ⟨c.T_ok, rfl⟩,
    ⟨read.ok, read.eval.trans (hc.first (ConcreteEngine.rounds_pos h.hk))⟩,
    fun x ↦ h.live_read ⟨trivial, rfl⟩, ?_⟩
  intro y
  have ix : Reads u a (Γ := Scope.empty.indexed) ((), (e.symm y.val).val) 4 b idx
      (e.symm y.val).val := ⟨trivial, rfl⟩
  have r := lookup_spec h.hk layout ℕ (i := 5) (by decide) ix
    ((e.symm y.val).isLt.trans_le (vector_le h.raw.sites_le))
  exact ⟨r.ok, r.eval.trans (hc.count y)⟩

/-- The actual table on the whole site type agrees with the game, for any
oracle and step size producing the recorded history. -/
theorem emit_spec (o : Updates.Oracle G.I ↥G.S ℝ) (η : ℝ)
    (hc : Counts u a e (o.action η) (T (U u.k))) :
    Runs u b 3 {3} ∅ a emit ∧ ∀ x, entry ℕ (emit.run u a) (base u.k 3 + (e.symm x).val) =
      G.ticks o η (T (U u.k)) x := by
  obtain ⟨layout, _, _, _, room⟩ := space_le hb
  have size := vector_le h.raw.sites_le
  let F := fun i ↦ if hi : i < Fintype.card X then G.ticks o η (T (U u.k)) (e ⟨i, hi⟩) else 0
  have step : ∀ i < Fintype.card X, ∀ m, FillPost 4 fillSlot (base u.k 3) i F a m →
      Reads u m () 4 b value (F i) := by
    intro i hi m post
    have f := Effect.of_fillN post (hi.le.trans size) (by decide)
    have ctx := h.frame (a' := m)
      (fun l hl ↦ f.tableN 2 (by decide) (by decide) l (hl.trans_le size))
      (fun _ l hl ↦ f.passR l (hl.trans_lt
        ((h.row_lt (Fin.last t)).trans_le (h.rows.trans h.copies))))
    have rep := represents ctx hb (hc.through f (by decide) (by decide) h.raw.sites_le)
    have query : Reads u m (Γ := Scope.empty) () 4 b (scalar ℕ fillSlot)
        (e.symm (e ⟨i, hi⟩)).val := by
      rw [e.symm_apply_apply]
      exact scalar_spec (by decide) post.index
    dsimp only [F]
    rw [dite_eq_left hi]
    exact ArrayTicks.ticks_spec G o η rep (ConcreteEngine.rounds_pos h.hk) h.hk
      h.raw.sites_le (h.controls (Γ := Scope.empty) (v := ())).G_le query
  obtain ⟨safe, post⟩ := fill_spec h.hk layout 3 siteCount value (by decide) (by decide)
    h.raw.count size room step
  refine ⟨Runs.of_fillN safe post size (by decide), fun x ↦ ?_⟩
  simpa only [emit, F, dite_eq_left (e.symm x).isLt, Fin.eta, e.apply_symm_apply] using
    post.written _ (e.symm x).isLt

end OnlineMetricMatching.PathAllocation.ArrayVisitCounts
