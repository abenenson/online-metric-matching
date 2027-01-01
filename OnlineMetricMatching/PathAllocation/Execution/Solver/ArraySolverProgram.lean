module

public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverProgramCode

/-!
# Correctness of the array solver

`State` pairs the typed weights with the exact action history summarized by the
counters. `body_spec` advances both without changing the round slot. The traversal
then increments that slot. `checked` gives the batch contract at a fixed policy
for the input size, and `free` removes all scalar checks.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySolverProgram

open LocalArrays ArrayLayout
open ArrayPacket (packet)
open ArrayWeightFrame (Cells context_frame indices_frame)
open ArrayVisitCounts (Counts)
open ArraySolverData (oracle eta)
open SolverSettings (T)
open SolverCaps (U)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
  {t : ℕ} {u : Input} {a : Mem} {b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {Q : ℕ → ScalarChecks}

/-- At entry to round j, only occupied keys of the current weights matter.
The counters contain exactly the first j replies. -/
structure State (u : Input) (e : Fin (Fintype.card X) ≃ X)
    (G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k) (hS : G.S.Nonempty)
    (j : ℕ) (m : Mem) : Prop where
  cells : Cells G e ((oracle G hS).weights (eta u.k) j) m 0
  visits : Counts u m e ((oracle G hS).action (eta u.k)) j

private theorem fill_le (hb : cost u.k ≤ b) : ArrayWeightFill.budget packet u.k ≤ b :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb)

private theorem visits_le (hb : cost u.k ≤ b) : ArrayVisitCounts.budget u.k ≤ b :=
  (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb)

private theorem reply_le (hb : cost u.k ≤ b) : ArrayReplyCommand.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (fill_le hb))

variable (h : ArrayGameInput.Context u a 4 b e run G)
  (hb : cost u.k ≤ b) (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8)
  (basic : Watch.Basic (Q u.k)) (tests : Tests (Q u.k) u run) (one : Watch.Accepts (Q u.k) 1)

local notation "V" => VertexSlots.slots G.H e
local notation "E" => GameSlots.entries G e V
local notation "𝒪" => (oracle G h.nonempty)
local notation "η" => (eta u.k)

include h

omit [ScanOrder X] in
private theorem cells_keep {w : Updates.Point G.I} {m m' : Mem} {c : ℕ} {N R : Finset ℕ}
    (hw : Cells G e w m 0) (f : Effect u.k c N R m m') (h0 : 0 ∉ R) :
    Cells G e w m' 0 :=
  fun l i ↦ (f.tableR 0 (by decide) h0 _
    (((E).bounded ⟨l, i⟩).trans_le (ArrayWeightFrame.size_le h))).trans (hw l i)

private theorem keep {m m' : Mem} {j : ℕ} (st : State u e G h.nonempty j m)
    (f : Effect u.k 2 ∅ ∅ m m') : State u e G h.nonempty j m' :=
  ⟨cells_keep h st.cells f (by decide),
    st.visits.through f (by decide) (by decide) h.raw.sites_le⟩

-- Preservation of the first entry compensates for the slice-wide permission.
omit h [Nonempty X] [MetricSpace X] [ScanOrder X] in
private theorem counts_keep {S : Finset X} {act : ℕ → ↥S} {j : ℕ} {m : Mem}
    (size : Fintype.card X ≤ u.k) (prior : Counts u a e act j)
    (f : Effect u.k 3 {6} ∅ a m) (first : entry ℕ m (base u.k 6) = entry ℕ a (base u.k 6)) :
    Counts u m e act j := by
  have same : entry ℕ m (base u.k 6 + 0) = entry ℕ a (base u.k 6 + 0) := by
    rw [Nat.add_zero]
    exact first
  exact ⟨fun y ↦ (f.tableN 5 (by decide) (by decide) _
    ((e.symm y.val).isLt.trans_le (vector_le size))).trans (prior.count y),
    fun pos ↦ same.trans (prior.first pos)⟩

-- Compose on the actual intermediate memories before substituting the four programs.
omit h in
private theorem compose {p q r s : Stmt} {P : ScalarChecks}
    (hp : Watch.Spec P u b 3 {6} ∅ a p)
    (hq : Watch.Spec P u b 3 {5,6} ∅ (p.run u a) q)
    (hr : Watch.Spec P u b 3 ∅ {1} (q.run u (p.run u a)) r)
    (hs : Watch.Spec P u b 3 ∅ {0} (r.run u (q.run u (p.run u a))) s) :
    Watch.Spec P u b 3 {5,6} {0,1} a (.seq (.seq p q) (.seq r s)) :=
  ((hp.seq hq).seq (hr.seq hs)).weaken le_rfl (by decide) (by decide)

include hb hr hi basic tests one

/-- Neither initialization requires a precondition on old table entries. -/
theorem start_spec :
    Watch.Spec (Q u.k) u b 3 {5} {0} a (start run) ∧
    State u e G h.nonempty 0 ((start run).run u a) := by
  have bound := (ArrayReplyCommand.weights_le _).trans (reply_le hb)
  obtain ⟨init, written, _⟩ := Watch.initWeights_spec h hr hi bound basic tests.count
    tests.current tests.one one
  have hw : Cells G e ((𝒪).weights η 0) ((Stmt.initWeights run).run u a) 0 :=
    fun l i ↦ written _ ((E).bounded ⟨l, i⟩)
  obtain ⟨reset, empty⟩ := ArrayVisitCounts.init_spec (context_frame h init.effect (by decide))
    (visits_le hb) ((𝒪).action η)
  exact ⟨(init.seq ⟨reset, tests.init _⟩).weaken le_rfl (by decide) (by decide),
    cells_keep h hw reset.effect (by decide), empty⟩

variable (ho : ∀ x : X, (ScanOrder.index x).val = (e.symm x).val) (weights : Weights Q)
include ho weights

/-- The reply scan changes only the latest action in slice six. The visit
update retains this action while installing the first one on round zero.
The packet and copy can then use the full next table, including its padding. -/
theorem body_spec {j : ℕ} (hj : j < T (U u.k)) (idx : a.nat (2 * roundSlot) = j)
    (st : State u e G h.nonempty j a) :
    Watch.Spec (Q u.k) u b 3 {5,6} {0,1} a (body run) ∧
    State u e G h.nonempty (j+1) ((body run).run u a) := by
  obtain ⟨scan, latest, first⟩ :=
    ArrayReplyCommand.command_spec h (reply_le hb) hr hi ho j st.cells
  have counts := counts_keep h.raw.sites_le st.visits scan.effect first
  obtain ⟨inc, visits, chosen⟩ := ArrayVisitCounts.update_spec
    (context_frame h scan.effect (by decide)) (visits_le hb) counts
    ((scan.effect.namedN roundSlot (by decide)).trans idx) latest
  have eff := scan.effect.union inc.effect
  have h' := context_frame h eff (by decide)
  obtain ⟨r, i⟩ := indices_frame hr hi eff (by decide)
  obtain ⟨fill, nextCells, all⟩ := ArrayWeightFill.packet_spec h' (fill_le hb) r i j
    (cells_keep h st.cells eff (by decide)) chosen basic tests.count tests.next
    tests.value one (weights h (j+1) hj)
  obtain ⟨r', i'⟩ := indices_frame r i fill.effect (by decide)
  obtain ⟨copy, written⟩ := Watch.copyWeights_spec (context_frame h' fill.effect (by decide))
    r' i' ((ArrayReplyCommand.weights_le _).trans (reply_le hb)) basic tests.count
    tests.current tests.source all
  refine ⟨compose ⟨scan, tests.reply _⟩ ⟨inc, tests.update _⟩ fill copy, ?_⟩
  rw [body, Stmt.run, Stmt.run, Stmt.run]
  refine ⟨fun l p ↦ ?_,
    visits.through (fill.effect.union copy.effect) (by decide) (by decide) h.raw.sites_le⟩
  exact (written _ ((E).bounded ⟨l, p⟩)).trans (nextCells l p)

/-- The count expression and the scalar increments preserve both components
of the invariant. The loop itself protects the two enclosing counters. -/
theorem loop_spec (st : State u e G h.nonempty 0 a) :
    Watch.Spec (Q u.k) u b 2 {5,6} {0,1} a (loop run) ∧
    State u e G h.nonempty (T (U u.k)) ((loop run).run u a) := by
  have ctl := h.controls (Γ := Scope.empty) (v := ())
  have read : ArraySites.Reads u a () 4 b rounds (T (U u.k)) := ⟨ctl.T_ok, rfl⟩
  have room : 2 * (4 + rounds.extra) ≤ b := (Nat.le_add_left ..).trans hb
  obtain ⟨spec, doneState, _⟩ := Watch.Spec.traverse
    (c := roundSlot) (N := {5,6}) (R := {0,1}) (body := body run)
    basic (tests.length a 4) (by decide) read ctl.T_le room (State u e G h.nonempty)
    (by
      intro m f _
      exact keep h st ((Effect.of_frame f (by decide)).trans
        (Effect.of_frame (Frame.putN m roundSlot 0) le_rfl)))
    (by
      intro j hj m idx inv eff
      obtain ⟨r, i⟩ := indices_frame hr hi eff le_rfl
      obtain ⟨step, post⟩ := body_spec (context_frame h eff (by decide)) hb r i
        basic tests one ho weights hj idx inv
      exact ⟨step.weaken (by decide) le_rfl le_rfl,
        (step.effect.namedN roundSlot (by decide)).trans idx,
        keep h post (Effect.of_frame (Frame.putN _ roundSlot _) le_rfl)⟩)
  exact ⟨spec, doneState⟩

omit h hb hr hi basic tests one ho weights

/-- One policy per input size for the entire execution, including every call
to the packet dispatcher. The emitted service agrees at all sites. -/
theorem checked (basic : ∀ k, Watch.Basic (Q k))
    (tests : ∀ (u : Input) run, Tests (Q u.k) u run)
    (one : ∀ k, Watch.Accepts (Q k) 1) (weights : Weights Q) :
    ArrayBatch.Solves Q solve cost := by
  intro X _ _ _ _ t u a b e run G h hb hr hi ho
  obtain ⟨init, st⟩ := start_spec h hb hr hi (basic _) (tests u run) (one _)
  obtain ⟨r, i⟩ := indices_frame hr hi init.effect (by decide)
  obtain ⟨iter, post⟩ := loop_spec (context_frame h init.effect (by decide)) hb r i
    (basic _) (tests u run) (one _) ho weights st
  obtain ⟨emit, out⟩ := ArrayVisitCounts.emit_spec
    (context_frame (context_frame h init.effect (by decide)) iter.effect (by decide))
    (visits_le hb) (oracle G h.nonempty) (eta u.k) post.visits
  have last : Watch.Spec (Q u.k) u b 3 {3} ∅
      ((loop run).run u ((start run).run u a)) ArrayVisitCounts.emit :=
    ⟨emit, (tests u run).emit _⟩
  refine ⟨?_, fun x ↦ ?_⟩
  · exact ((init.weaken (by decide : 2 ≤ 3) le_rfl le_rfl).seq
      (iter.seq (last.weaken (by decide) le_rfl le_rfl))).weaken le_rfl (by decide) (by decide)
  rw [solve, Stmt.run, Stmt.run, ConcreteEngine.run_eq]
  exact out x

/-- Unconditional service contract for the unrestricted interpreter. -/
theorem free : ArrayBatch.Solves (fun _ ↦ Watch.free) solve cost := by
  refine checked (fun _ ↦ Watch.free_basic) tests_free (fun _ ↦ Watch.accepts_free _) ?_
  intro X _ _ _ _ t u a b e run G h j hj l i
  exact Watch.accepts_free _

end OnlineMetricMatching.PathAllocation.ArraySolverProgram
