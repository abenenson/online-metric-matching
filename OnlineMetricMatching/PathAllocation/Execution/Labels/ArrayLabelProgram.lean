module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayRemap

/-!
# Reconciling the selected row

`init` starts with an empty virtual vector and the identity on copies.
`command` implements `EnsembleLabels.update`. Both replacement arrays
are complete before either old array is overwritten. The caller receives
the newest physical label in a scalar and keeps control of the pass record.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLabelProgram

open LocalArrays ArrayLayout ScanOrder
open ArraySites (Reads)
open ArrayLabelRead (Sites Tokens Forward)

variable {L X : Type} [ScanOrder L] {n b : ℕ} {u : Input} {a z : Mem}

/-- Selected virtual labels and the physical image of every copy. -/
structure Pair (u : Input) (a : Mem) (old : Fin n → L) (perm : L → L) : Prop where
  virtual : ∀ i, entry ℕ a (base u.k 9 + i.val) = (index (old i)).val
  physical : ∀ l, entry ℕ a (base u.k 10 + (index l).val) = (index (perm l)).val

variable {old : Fin n → L} {perm : L → L}

/-- Calls may reuse all other tables, including the replacement arrays. -/
theorem Pair.through {c : ℕ} {N R : Finset ℕ} (h : Pair u a old perm)
    (hn : n ≤ u.k) (hl : size (α := L) ≤ u.k) (e : Effect u.k c N R a z)
    (h9 : 9 ∉ N) (h10 : 10 ∉ N) : Pair u z old perm :=
  ⟨fun i ↦ (e.tableN 9 (by decide) h9 _ (i.isLt.trans_le (vector_le hn))).trans (h.virtual i),
   fun l ↦ (e.tableN 10 (by decide) h10 _
     ((index l).isLt.trans_le (vector_le hl))).trans (h.physical l)⟩

/-- Set up the physical map before the first arrival. -/
def init : Stmt :=
  Expr.fill (baseE 10) Expr.m (Expr.scalar ℕ fillSlot) 4 fillSlot

/-- The new token vector includes the current arrival. -/
def count : Expr Scope.empty ℕ := ArrayRemap.lengthE.succ

/-- Pick by rank at the current token, falling back to copy number zero. -/
def label : Expr Scope.empty ℕ :=
  ArrayLabelRead.labels count (Expr.lit 0) (Expr.scalar ℕ fillSlot)

/-- Apply the forward map first and the old physical map second. -/
def image : Expr Scope.empty ℕ :=
  lookup ℕ 10 (lookup ℕ 13 (Expr.scalar ℕ fillSlot))

/-- Physical image of the first virtual label after replacement. -/
def newest : Expr Scope.empty ℕ :=
  lookup ℕ 10 (lookup ℕ 9 (Expr.lit 0))

/-- Stage both arrays while the old ones are still readable. -/
def prepare : Stmt :=
  .seq (Expr.fill (baseE 11) count label 4 fillSlot)
    (.seq ArrayRemap.command (Expr.fill (baseE 12) Expr.m image 4 fillSlot))

/-- Copy only the occupied part of the virtual vector and the entire map. -/
def install : Stmt :=
  .seq (Expr.copySlice ℕ (baseE 9) (baseE 11) count 4 fillSlot)
    (Expr.copySlice ℕ (baseE 10) (baseE 12) Expr.m 4 fillSlot)

/-- Compute the replacements, install them, then read the newest physical label. -/
def command : Stmt := .seq prepare (.seq install (newest.assign 4 roundSlot))

/-- Scratch bound for one fill, including its named scalars. -/
def room (i : ℕ) (N e : Expr Scope.empty ℕ) : ℕ :=
  2 * (4 + Expr.fillExtra (baseE i) N e fillSlot)

/-- The fills and final scalar assignment reuse the same scratch space. -/
def scratch : ℕ :=
  max (room 10 Expr.m (Expr.scalar ℕ fillSlot)) <|
  max (room 11 count label) <|
  max (room 12 Expr.m image) <|
  max (room 9 count (Expr.source ℕ (baseE 11) fillSlot)) <|
  max (room 10 Expr.m (Expr.source ℕ (baseE 12) fillSlot)) (2 * (4 + newest.extra))

/-- A common bound for initialization and every update. -/
def budget (k : ℕ) : ℕ := ArrayRemap.budget k + scratch

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayRemap.budget_poly (.const _)

variable (hb : budget u.k ≤ b) (hm : u.m = size (α := L)) (hl : size (α := L) ≤ u.k)

include hb in
private theorem bounds : ArrayLayout.budget u.k ≤ b ∧ ArrayRemap.budget u.k ≤ b ∧
    room 10 Expr.m (Expr.scalar ℕ fillSlot) ≤ b ∧ room 11 count label ≤ b ∧
    room 12 Expr.m image ≤ b ∧ room 9 count (Expr.source ℕ (baseE 11) fillSlot) ≤ b ∧
    room 10 Expr.m (Expr.source ℕ (baseE 12) fillSlot) ≤ b ∧ 2 * (4 + newest.extra) ≤ b := by
  unfold budget at hb
  have remap := (Nat.le_add_right _ _).trans hb
  exact ⟨(Nat.le_add_right _ _).trans remap, remap,
    by simpa only [scratch, max_le_iff] using (Nat.le_add_left _ _).trans hb⟩

include hb hm hl in
/-- No initial token or table contents are required. -/
theorem init_spec (hk : 1 ≤ u.k) :
    Runs u b 1 {10} ∅ a init ∧ Pair u (init.run u a) (Fin.elim0 : Fin 0 → L) id := by
  obtain ⟨safe, post⟩ := fill_spec (a := a) (F := id) hk (bounds hb).1
    10 Expr.m (Expr.scalar ℕ fillSlot) (by decide) (by decide : fillSlot < 4)
    ⟨trivial, hm⟩ (vector_le hl) (bounds hb).2.2.1
    (fun _ _ _ p ↦ scalar_spec (by decide) p.index)
  exact ⟨(Runs.of_fillN safe post (vector_le hl) (by decide)).weaken (by decide) le_rfl le_rfl,
    fun i ↦ Fin.elim0 i, fun l ↦ post.written _ (index l).isLt⟩

private theorem count_spec (row : a.nat (2*rowSlot) = n) :
    Reads u a () 4 b count (n+1) :=
  ⟨⟨(by decide : rowSlot < 4), trivial⟩, congrArg Nat.succ row⟩

/-- Both temporary tables are vectors in their respective scan orders. -/
private def codes (f : Fin n → L) (j : ℕ) : ℕ :=
  if h : j < n then (index (f ⟨j, h⟩)).val else 0

private theorem codes_at (f : Fin n → L) (i : Fin n) :
    codes f i.val = (index (f i)).val := by
  simp [codes, i.isLt]

private def Staged (u : Input) (a : Mem) (ys : Fin n → L) (f : L → L) : Prop :=
  LocalArrays.Slice a (base u.k 11) n (codes ys) ∧
    LocalArrays.Slice a (base u.k 12) (size (α := L)) (codes (f ∘ index.symm))

include hb hm hl in
private theorem install_spec {ys : Fin (n+1) → L} {f : L → L}
    (hn : n+1 ≤ u.k) (row : a.nat (2*rowSlot) = n) (h : Staged u a ys f) :
    Runs u b 1 {9, 10} ∅ a install ∧ Pair u (install.run u a) ys f := by
  obtain ⟨layout, _, _, _, _, r9, r10, _⟩ := bounds hb
  have hk : 1 ≤ u.k := Nat.le_trans (Nat.succ_pos n) hn
  obtain ⟨s9, p9⟩ := copy_spec hk layout count (dst := 9) (by decide) (by decide)
    (by decide) (by decide : fillSlot < 4) (count_spec row) (vector_le hn) h.1 r9
  have a9 := Runs.of_fillN s9 p9 (vector_le hn) (by decide)
  have keep := a9.effect.sliceN h.2 (by decide) (by decide) (vector_le hl)
  obtain ⟨s10, p10⟩ := copy_spec hk layout Expr.m (dst := 10) (by decide) (by decide)
    (by decide) (by decide : fillSlot < 4) ⟨trivial, hm⟩ (vector_le hl) keep r10
  have a10 := Runs.of_fillN s10 p10 (vector_le hl) (by decide)
  refine ⟨(a9.seq a10).weaken (by decide) (by decide) (by decide), ?_⟩
  rw [install, Stmt.run]
  have v := a10.effect.sliceN p9.written (by decide) (by decide) (vector_le hn)
  refine ⟨fun i ↦ (v _ i.isLt).trans (codes_at ys i), fun l ↦ ?_⟩
  exact (p10.written _ (index l).isLt).trans (by rw [codes_at, Function.comp_apply,
    Equiv.symm_apply_apply])

include hb hl in
private theorem newest_spec {ys : Fin (n+1) → L} {f : L → L}
    (hn : n+1 ≤ u.k) (h : Pair u a ys f) :
    Reads u a () 4 b newest (index (f (ys 0))).val := by
  have hk : 1 ≤ u.k := Nat.le_trans (Nat.succ_pos n) hn
  have first : Reads u a (Γ := Scope.empty) () 4 b (lookup ℕ 9 (Expr.lit 0))
      (index (ys 0)).val := by
    rw [← h.virtual 0]
    exact lookup_spec hk (bounds hb).1 ℕ (by decide) ⟨Nat.zero_le _, rfl⟩
      ((0 : Fin (n+1)).isLt.trans_le (vector_le hn))
  rw [← h.physical]
  exact lookup_spec hk (bounds hb).1 ℕ (by decide) first
    ((index (ys 0)).isLt.trans_le (vector_le hl))

include hb hm hl in
private theorem compose_spec {g : L → L} (hk : 1 ≤ u.k) (pair : Pair u a old perm)
    (forward : Forward u a g) :
    Runs u b 1 {12} ∅ a (Expr.fill (baseE 12) Expr.m image 4 fillSlot) ∧
    LocalArrays.Slice ((Expr.fill (baseE 12) Expr.m image 4 fillSlot).run u a) (base u.k 12)
      (size (α := L)) (codes ((perm ∘ g) ∘ index.symm)) := by
  obtain ⟨layout, _, _, _, r12, _⟩ := bounds hb
  have len := vector_le hl
  obtain ⟨safe, post⟩ := fill_spec (a := a) (F := codes ((perm ∘ g) ∘ index.symm))
    hk layout 12 Expr.m image (by decide) (by decide : fillSlot < 4)
    ⟨trivial, hm⟩ len r12 (by
      intro j hj m p
      have e := Effect.of_fillN p (hj.le.trans len) (by decide)
      have keep : Forward u m g := fun l ↦
        (e.tableN 13 (by decide) (by decide) _ ((index l).isLt.trans_le len)).trans (forward l)
      let x : L := index.symm ⟨j, hj⟩
      have counter : m.nat (2*fillSlot) = (index x).val := by
        simpa only [x, Equiv.apply_symm_apply] using p.index
      have read := ArrayLabelRead.forward_spec layout hl keep (x := x) (Γ := Scope.empty)
        (scalar_spec (v := ()) (by decide : fillSlot < 4) counter)
      have h := e.lookupN hk layout (i := 10) (by decide) (by decide) read
        ((index (g x)).isLt.trans_le len)
      rw [pair.physical] at h
      rw [codes, dite_eq_left hj]
      exact h)
  exact ⟨(Runs.of_fillN safe post len (by decide)).weaken (by decide) le_rfl le_rfl, post.written⟩

variable [ScanOrder X] [DecidableEq X]
  {v : L → X} {y : Fin (n+1) → X} {d : L}

include hb hm hl in
private theorem labels_spec (nk : n+1 ≤ u.k) (row : a.nat (2*rowSlot) = n)
    (hv : Sites u b v) (hy : Tokens u a y) (hd : (index d).val = 0) :
    let fill := Expr.fill (baseE 11) count label 4 fillSlot
    Runs u b 1 {11} ∅ a fill ∧ LocalArrays.Slice (fill.run u a) (base u.k 11) (n+1)
      (codes (EnsembleLabels.labels v y d)) := by
  obtain ⟨layout, _, _, r11, _⟩ := bounds hb
  have hk := (Nat.succ_pos n).trans_le nk
  have len := vector_le nk
  let ys := EnsembleLabels.labels v y d
  obtain ⟨safe, post⟩ := fill_spec (a := a) (F := codes ys) hk layout 11 count label
    (by decide) (by decide : fillSlot < 4) (count_spec row) len r11 (by
      intro j hj m p
      have e := Effect.of_fillN p (hj.le.trans len) (by decide)
      have keep : Tokens u m y := fun i ↦
        (e.tableN 8 (by decide) (by decide) _ (i.isLt.trans_le len)).trans (hy i)
      rw [codes, dite_eq_left hj]
      exact ArrayLabelRead.labels_spec layout hm hl hv nk keep (r := ⟨j, hj⟩) (d := d)
        (fallback := Expr.lit 0) (J := Expr.scalar ℕ fillSlot)
        (count_spec ((e.namedN rowSlot (by decide)).trans row))
        ⟨Nat.zero_le _, hd.symm⟩ (scalar_spec (by decide) p.index))
  exact ⟨(Runs.of_fillN safe post len (by decide)).weaken (by decide) le_rfl le_rfl, post.written⟩

variable [DecidableEq L]

include hb hm hl in
private theorem prepare_spec (hn : n+1 ≤ u.m) (row : a.nat (2*rowSlot) = n)
    (hv : Sites u b v) (hy : Tokens u a y) (pair : Pair u a old perm) (hd : (index d).val = 0) :
    let out := EnsembleLabels.update v old perm y d
    Runs u b 1 {11, 12, 13, 14} ∅ a prepare ∧ Staged u (prepare.run u a) out.virtual out.perm := by
  have nk := hn.trans (hm.trans_le hl)
  have hk := (Nat.succ_pos n).trans_le nk
  have len := vector_le nk
  let ys := EnsembleLabels.labels v y d
  obtain ⟨start, post⟩ := labels_spec hb hm hl nk row hv hy hd
  have pair' := pair.through (Nat.le_of_succ_le nk) hl start.effect (by decide) (by decide)
  obtain ⟨run, forward⟩ := ArrayRemap.command_spec (bounds hb).2.1 hm hl hn
    ((start.effect.namedN rowSlot (by decide)).trans row) pair'.virtual
    (new := ys) (fun i ↦ (post _ i.isLt).trans (codes_at ys i))
  have still := pair'.through (Nat.le_of_succ_le nk) hl run.effect (by decide) (by decide)
  obtain ⟨last, table⟩ := compose_spec hb hm hl hk still forward
  have keep := run.effect.sliceN post (by decide) (by decide) len
  have rest := (run.weaken (by decide : 1 ≤ 2) le_rfl le_rfl).seq last
  refine ⟨(start.seq rest).weaken le_rfl (by decide) (by decide), ?_⟩
  rw [prepare, Stmt.run, Stmt.run]
  exact ⟨last.effect.sliceN keep (by decide) (by decide) len, table⟩

include hb hm hl in
/-- Install the exact updated pair and return the physical copy number at
address four. The fallback is the copy numbered zero. No capacity or
injectivity assumption enters this implementation. -/
theorem command_spec (hn : n+1 ≤ u.m) (row : a.nat (2*rowSlot) = n)
    (hv : Sites u b v) (hy : Tokens u a y) (pair : Pair u a old perm) (hd : (index d).val = 0) :
    let out := EnsembleLabels.update v old perm y d
    Runs u b 1 {9, 10, 11, 12, 13, 14} ∅ a command ∧
      Pair u (command.run u a) out.virtual out.perm ∧
      (command.run u a).nat 4 = (index out.answer).val := by
  have nk := hn.trans (hm.trans_le hl)
  obtain ⟨p, staged⟩ := prepare_spec hb hm hl hn row hv hy pair hd
  obtain ⟨q, installed⟩ := install_spec hb hm hl nk
    ((p.effect.namedN rowSlot (by decide)).trans row) staged
  obtain ⟨_, _, _, _, _, _, _, space⟩ := bounds hb
  obtain ⟨r, answer⟩ := Runs.assign (by decide : 1 ≤ roundSlot) (by decide : roundSlot < 4)
    (newest_spec hb hl nk installed) space
  refine ⟨(p.seq (q.seq r)).weaken le_rfl (by decide) (by decide), ?_⟩
  rw [command, Stmt.run, Stmt.run]
  exact ⟨installed.through nk hl r.effect (by decide) (by decide), answer⟩

end OnlineMetricMatching.PathAllocation.ArrayLabelProgram
