module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleInsertCore

/-!
# Inserting a request in all ensemble rows

The count loop uses one positive increment per row. Its invariant records
which rows already include the request. The token loop stages the old
vector in slice fifteen before prepending the new site in slice eight.
`insert_spec` requires no validity condition on the represented state.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleInsert

open LocalArrays ArrayLayout
open ArraySites (Reads)
open ScanOrder (size)
open EnsembleScript (State)
open ArrayRows (Rep NatExpr reg site)
open scoped Classical

variable {X : Type} [ScanOrder X] {D n b k : ℕ} {u : Input} {m z : Mem} {a : X}

private def partialRows (a : X) (st : State D X n) (j : ℕ) : State D X n :=
  { st with rows := fun i x ↦ st.rows i x + if i.val < j then unitAt a x else 0 }

omit [ScanOrder X] in
private theorem partialRows_next (a : X) (st : State D X n) (i : Fin D) :
    ArrayRows.bump (partialRows a st i.val) true i a = partialRows a st (i.val+1) := by
  unfold ArrayRows.bump partialRows
  congr 1
  funext r x
  rcases lt_trichotomy r i with h | rfl | h
  · simp [h.ne, show r.val < i.val from h, show r.val < i.val+1 from Nat.lt_succ_of_lt h]
  · simp [unitAt]
  · simp [h.ne', show ¬r.val < i.val from h.not_gt,
      show ¬r.val < i.val+1 from Nat.not_lt_of_le h]

private theorem framed {l t : ℕ} {st : State D X n} {rb tb : ℕ}
    (p : Rep rb tb m st) (f : Frame l t m z) : Rep rb tb z st := by
  constructor
  · intro i x
    unfold ArrayRows.value
    rw [f.entry_eq ℕ, f.entry_eq ℕ]
    exact p.rows i x
  exact fun j ↦ (f.entry_eq ℕ _).trans (p.tokens j)

private theorem plus_effect {j : ℕ} (hj : j < W k)
    (keep : ArrayRows.Keeps 24 (· ≠ base k 7 + j) m z) : Effect k 8 {7} ∅ m z := by
  refine ⟨fun i hi ↦ keep.namedN i (by omega), fun i hi ↦ keep.namedR i (by omega),
    ?_, fun _ _ ↦ keep.reals _, ?_, fun _ _ _ _ _ ↦ keep.reals _⟩
  · intro r hr
    have := pass_before 7 (le_refl k)
    exact keep.outside _ (by omega)
  intro i _ e r hr
  have ne : i ≠ 7 := fun eq ↦ e (Finset.mem_singleton.mpr eq)
  have := ArrayLayout.disjoint ne (le_refl (W k)) (le_refl (W k))
  exact keep.outside _ (by omega)

/-- Compute the number of rows from the input size. -/
def rowCount : NatExpr := ArrayControls.G * ArrayControls.M

/-- Increment the positive counter at the current row and requested site. -/
def plus : Stmt := ArrayRows.add 24 true (reg 4) (reg 6) (reg 8) (reg 3)

/-- Visit every row in order using slot eight as the row index. -/
def increment : Stmt := rowCount.traverse 24 8 plus

private theorem increment_spec {st : State (height u.k) X n}
    (hn : n+1 ≤ u.k) (hs : size (α := X) ≤ u.k) (hb : budget u.k ≤ b)
    (ha : m.nat (2*3) = site a) (hr : m.nat (2*4) = base u.k 7)
    (hc : m.nat (2*6) = size (α := X)) (p : Rep (base u.k 7) (base u.k 8) m st) :
    Runs u b 8 {7} ∅ m increment ∧
      Rep (base u.k 7) (base u.k 8) (increment.run u m)
        ({ st with rows := addRequest st.rows a }) := by
  have hk : 1 ≤ u.k := by omega
  have lit := scratch_le hb
  have f := fits hk hs (show n ≤ u.k by omega) hb
  have input : ArrayControls.Fits Expr.k u m (Γ := Scope.empty) () 24 b :=
    ⟨hk, fun _ ↦ trivial⟩
  have count : ArrayControls.Fits rowCount u m (Γ := Scope.empty) () 24 b :=
    (input.pow (by decide) (by omega)).mul (input.pow (by decide) (by omega))
  have read : Reads u m () 24 b rowCount (height u.k) := ⟨count.safe f.height, rfl⟩
  let I := fun j z ↦ Rep (base u.k 7) (base u.k 8) z (partialRows a st j)
  have start : partialRows a st 0 = st := by simp [partialRows]
  have finish : partialRows a st (height u.k) = { st with rows := addRequest st.rows a } := by
    unfold partialRows addRequest
    simp
  obtain ⟨run, post, _⟩ := Runs.traverse (N := {7}) (R := ∅) (body := plus)
    (show 8 < 24 by decide) read f.height (le_trans (by decide) lit) I
    (by
      intro z frame _
      unfold I
      rw [start]
      exact framed (framed p frame) (Frame.putN z 8 0))
    (by
      intro j hj z idx inv e
      let i : Fin (height u.k) := ⟨j, hj⟩
      have named (l : ℕ) (hl : l < 8) {v : ℕ} (h : m.nat (2*l) = v) :
          Reads u z () 24 b (reg l) v :=
        scalar_spec (by omega) ((e.namedN l hl).trans h)
      have room : ArrayRows.addRoom 24 b true (reg 4) (reg 6) (reg 8) (reg 3) :=
        le_trans (by decide) lit
      obtain ⟨safe, rep, keep⟩ := ArrayRows.add_spec (i := i) (x := a) f inv
        (named 4 (by decide) hr) (named 6 (by decide) hc)
        (scalar_spec (i := 8) (by decide) idx) (named 3 (by decide) ha) room
      have off := ArrayRows.offset_lt i a
      have limit := counters_le hk hs
      have fit : 2 * ArrayRows.offset i a < W u.k := by omega
      refine ⟨⟨safe, plus_effect fit keep⟩, (keep.namedN 8 (by decide)).trans idx, ?_⟩
      rw [partialRows_next a st i] at rep
      exact framed rep (Frame.putN _ 8 (j+1)))
  unfold I at post
  rw [finish] at post
  exact ⟨run, post⟩

/-- Copy the old token vector to temporary storage in its original order. -/
def stage : Stmt := fill 15 (reg 0) (lookup ℕ 8 (reg 8))

/-- Read the new head or the corresponding old token, newest first. -/
def shifted : NatExpr :=
  Expr.ifLE (reg 8) (Expr.lit 0) (reg 3) (lookup ℕ 15 (reg 8).pred)

/-- Write the extended vector using its new length in slot seven. -/
def prepend : Stmt := fill 8 (reg 7) shifted

private theorem shift_spec {n j : ℕ} {v : ℕ} {old : ℕ → ℕ}
    (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) (hn : n ≤ W u.k)
    (idx : z.nat (2*8) = j) (hj : j < n+1) (head : z.nat (2*3) = v)
    (temp : Slice z (base u.k 15) n old) :
    Reads u z () 24 b shifted (if j = 0 then v else old (j-1)) := by
  have r : Reads u z () 24 b (reg 8) j := scalar_spec (by decide) idx
  have tail (pos : ¬j ≤ 0) : Reads u z () 24 b (lookup ℕ 15 (reg 8).pred) (old (j-1)) := by
    have pred : Reads u z () 24 b (reg 8).pred (j-1) :=
      ⟨⟨r.ok, trivial⟩, congrArg (· - 1) r.eval⟩
    exact lookup_slice hk (layout_le hb) (by decide) pred (by omega) hn temp
  refine ⟨⟨r.ok, Nat.zero_le _, fun _ ↦ show 3 < 24 by decide,
    fun h ↦ (tail (by change ¬(reg 8).eval u z () ≤ 0 at h; rwa [r.eval] at h)).ok⟩, ?_⟩
  change (if (reg 8).eval u z () ≤ 0 then z.nat (2*3) else
    (lookup ℕ 15 (reg 8).pred).eval u z ()) = _
  rw [r.eval, head]
  by_cases h : j ≤ 0
  · rw [ite_eq_left h, ite_eq_left (Nat.eq_zero_of_le_zero h)]
  rw [ite_eq_right h, ite_eq_right (by omega), (tail h).eval]

private theorem tokens_spec {st : State (height u.k) X n}
    (hn : n+1 ≤ u.k) (hs : size (α := X) ≤ u.k) (hb : budget u.k ≤ b)
    (ho : m.nat (2*0) = n) (ha : m.nat (2*3) = site a) (hl : m.nat (2*7) = n+1)
    (p : Rep (base u.k 7) (base u.k 8) m st) :
    Runs u b 8 {8,15} ∅ m (.seq stage prepend) ∧
      Rep (base u.k 7) (base u.k 8) ((Stmt.seq stage prepend).run u m)
        (⟨st.rows, push a st.tokens⟩ : State (height u.k) X (n+1)) := by
  have hk : 1 ≤ u.k := by omega
  have len := vector_le hn
  have oldLen : n ≤ W u.k := by omega
  let old := fun j ↦ entry ℕ m (base u.k 8+j)
  have copy : Runs u b 8 {15} ∅ m stage ∧ Slice (stage.run u m) (base u.k 15) n old := by
    apply fill_spec (F := old) hk hb (by decide) (scalar_spec (by decide) ho) oldLen (by decide)
    intro j hj z idx e
    exact e.lookupN hk (layout_le hb) (by decide) (by decide)
      (scalar_spec (by decide) idx) (hj.trans_le oldLen)
  obtain ⟨first, temp⟩ := copy
  let updated := fun j ↦ if j = 0 then site a else old (j-1)
  have write : Runs u b 8 {8} ∅ (stage.run u m) prepend ∧
      Slice (prepend.run u (stage.run u m)) (base u.k 8) (n+1) updated := by
    have length := (first.effect.namedN 7 (by decide)).trans hl
    apply fill_spec (F := updated) hk hb (by decide) (scalar_spec (by decide) length)
      len (by decide)
    intro j hj z idx e
    exact shift_spec hk hb oldLen idx hj
      ((e.namedN 3 (by decide)).trans ((first.effect.namedN 3 (by decide)).trans ha))
      (e.sliceN temp (by decide) (by decide) oldLen)
  obtain ⟨second, out⟩ := write
  have run : Runs u b 8 {8,15} ∅ m (.seq stage prepend) :=
    (first.seq second).weaken le_rfl (by decide) (by decide)
  refine ⟨run, ?_, ?_⟩
  · intro i x
    have limit := counters_le hk hs
    have off := ArrayRows.offset_lt i x
    have eq := run.effect.tableN 7 (by decide) (by decide)
    unfold ArrayRows.value ArrayRows.cell
    rw [Nat.add_assoc, eq _ (by omega), eq _ (by omega), ← Nat.add_assoc]
    exact p.rows i x
  intro j
  rw [Stmt.run, out j.val j.isLt]
  change updated j.val = site (push a st.tokens j)
  unfold push
  refine Fin.cases ?_ (fun t ↦ ?_) j
  · rw [Fin.cons_zero]
    rfl
  rw [Fin.cons_succ]
  exact p.tokens t

/-- Increment all rows before shifting the one selected token vector. -/
def insert : Stmt := .seq increment (.seq stage prepend)

/-- The inputs are the chronological index, site, row base, site count
and new length. Slot five is preserved even though token addresses here
are computed directly. No bound on either counter is used. -/
theorem insert_spec {st : State (height u.k) X n}
    (hn : n+1 ≤ u.k) (hs : size (α := X) ≤ u.k) (hb : budget u.k ≤ b)
    (ho : m.nat (2*0) = n) (ha : m.nat (2*3) = site a)
    (hr : m.nat (2*4) = base u.k 7) (hc : m.nat (2*6) = size (α := X))
    (hl : m.nat (2*7) = n+1) (p : Rep (base u.k 7) (base u.k 8) m st) :
    Runs u b 8 {7,8,15} ∅ m insert ∧
      Rep (base u.k 7) (base u.k 8) (insert.run u m) (EnsembleScript.insertToken a st) := by
  obtain ⟨inc, rows⟩ := increment_spec hn hs hb ha hr hc p
  obtain ⟨shift, post⟩ := tokens_spec hn hs hb
    ((inc.effect.namedN 0 (by decide)).trans ho) ((inc.effect.namedN 3 (by decide)).trans ha)
    ((inc.effect.namedN 7 (by decide)).trans hl) rows
  refine ⟨?_, post⟩
  exact (inc.seq shift).weaken le_rfl (by decide) (by decide)

end OnlineMetricMatching.PathAllocation.ArrayEnsembleInsert
