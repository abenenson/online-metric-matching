module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects
public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayLabelRead

/-!
# Computing the forward map from the oldest pair first

After j pairs the forward table represents the remap of the last j entries
of both lists. The next swap reads that table throughout the fill of a
different slice. Only a complete replacement is copied back.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRemap

open LocalArrays ArrayLayout ScanOrder
open ArraySites (Reads)
open ArrayLabelRead (Forward)
open EnsembleLabels (remap)

/-- Number of old tokens, held fixed during reconciliation. -/
def lengthE : Expr Scope.empty ℕ := Expr.scalar ℕ rowSlot

/-- The new vector starts one entry before its paired tail. -/
def position : Expr Scope.empty ℕ := lengthE.sub (Expr.scalar ℕ roundSlot)

/-- One output of the swap, indexed by the inner fill counter. -/
def value : Expr Scope.empty ℕ :=
  ArrayLabelRead.swap (lookup ℕ 11 position) (lookup ℕ 9 position.pred)
    (Expr.scalar ℕ fillSlot)

/-- No table or scratch initialization is needed before this fill. -/
def start : Stmt :=
  Expr.fill (baseE 13) Expr.m (Expr.scalar ℕ fillSlot) 4 fillSlot

/-- Read the old map for all inputs before overwriting it. -/
def step : Stmt :=
  .seq (Expr.fill (baseE 14) Expr.m value 4 fillSlot)
    (Expr.copySlice ℕ (baseE 13) (baseE 14) Expr.m 4 fillSlot)

/-- The traversal counter counts the pairs already processed. -/
def command : Stmt := .seq start (lengthE.traverse 4 roundSlot step)

/-- Each of the three fills and the enclosing traversal has fixed scratch size. -/
def room (i : ℕ) (e : Expr Scope.empty ℕ) : ℕ :=
  2 * (4 + Expr.fillExtra (baseE i) Expr.m e fillSlot)

def budget (k : ℕ) : ℕ :=
  ArrayLayout.budget k +
    max (max (room 13 (Expr.scalar ℕ fillSlot)) (2 * (4 + lengthE.extra)))
      (max (room 14 value) (room 13 (Expr.source ℕ (baseE 14) fillSlot)))

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayLayout.budget_poly (.const _)

variable {u : Input} {B n j : ℕ} {m z : Mem} {L : Type}

private theorem bounds (hb : budget u.k ≤ B) :
    ArrayLayout.budget u.k ≤ B ∧
    (room 13 (Expr.scalar ℕ fillSlot) ≤ B ∧ 2 * (4 + lengthE.extra) ≤ B) ∧
    room 14 value ≤ B ∧ room 13 (Expr.source ℕ (baseE 14) fillSlot) ≤ B := by
  unfold budget at hb
  exact ⟨(Nat.le_add_right _ _).trans hb,
    by simpa only [max_le_iff] using (Nat.le_add_left _ _).trans hb⟩

/-- The j oldest entries retain their original newest-first order. -/
private def suffix (v : Fin n → L) (h : j ≤ n) : Fin j → L :=
  fun i ↦ v ⟨n - j + i.val, by omega⟩

private theorem tail_suffix (v : Fin n → L) (h : j < n) :
    Fin.tail (suffix v (Nat.succ_le_of_lt h)) = suffix v h.le := by
  funext i
  change v ⟨n - (j+1) + i.succ.val, _⟩ = v ⟨n - j + i.val, _⟩
  exact congrArg v (Fin.ext (by simp only [Fin.val_succ]; omega))

private theorem suffix_all (v : Fin n → L) : suffix v le_rfl = v := by
  funext i
  simp [suffix]

variable [ScanOrder L] (hb : budget u.k ≤ B) (hm : u.m = size (α := L)) (hl : size (α := L) ≤ u.k)

include hb hm hl in
private theorem start_spec (hk : 1 ≤ u.k) :
    Runs u B 2 {13, 14} ∅ m start ∧ Forward u (start.run u m) (id : L → L) := by
  have len := vector_le hl
  obtain ⟨safe, post⟩ := ArrayLayout.fill_spec (a := m) (F := id) hk (bounds hb).1
    13 Expr.m (Expr.scalar ℕ fillSlot) (by decide) (by decide : fillSlot < 4)
    ⟨trivial, hm⟩ len (bounds hb).2.1.1
    (fun _ _ _ p ↦ scalar_spec (by decide) p.index)
  exact ⟨(Runs.of_fillN safe post len (by decide)).weaken (by decide) (by decide) le_rfl,
    fun x ↦ post.written _ (index x).isLt⟩

/-- The natural vector required by the fill and copy rules. Only values
strictly below the number of copies are used. -/
private def encode (f : L → L) (t : ℕ) : ℕ :=
  if h : t < size (α := L) then (index (f (index.symm ⟨t, h⟩))).val else 0

private theorem encode_index (f : L → L) (x : L) : encode f (index x).val = (index (f x)).val := by
  simp [encode, (index x).isLt]

private theorem forward_frame {s t : ℕ} {f : L → L} (h : Forward u m f)
    (fr : Frame s t m z) : Forward u z f :=
  fun x ↦ (fr.entry_eq ℕ _).trans (h x)

include hb hm hl in
private theorem step_spec (hk : 1 ≤ u.k) (f : L → L)
    (read : ∀ x : L, ∀ z : Mem, Effect u.k 3 {14} ∅ m z →
      z.nat (2 * fillSlot) = (index x).val → Reads u z () 4 B value (index (f x)).val) :
    Runs u B 3 {13, 14} ∅ m step ∧ Forward u (step.run u m) f := by
  have len := vector_le hl
  obtain ⟨safe, post⟩ := ArrayLayout.fill_spec (a := m) (F := encode f) hk (bounds hb).1
    14 Expr.m value (by decide) (by decide : fillSlot < 4)
    ⟨trivial, hm⟩ len (bounds hb).2.2.1 (by
      intro t ht z p
      have r := read (index.symm ⟨t, ht⟩) z (Effect.of_fillN p (ht.le.trans len) (by decide))
      rw [Equiv.apply_symm_apply] at r
      simpa only [encode, dite_eq_left ht] using r p.index)
  obtain ⟨safe', post'⟩ := ArrayLayout.copy_spec hk (bounds hb).1 Expr.m
    (dst := 13) (by decide) (by decide) (by decide) (by decide : fillSlot < 4)
    ⟨trivial, hm⟩ len post.written (bounds hb).2.2.2
  have first := Runs.of_fillN safe post len (by decide)
  have second := Runs.of_fillN safe' post' len (by decide)
  refine ⟨(first.weaken le_rfl (by decide) le_rfl).trans
    (second.weaken le_rfl (by decide) le_rfl), fun x ↦ ?_⟩
  rw [step, Stmt.run]
  exact (post'.written _ (index x).isLt).trans (encode_index f x)

variable [DecidableEq L] {old : Fin n → L} {new : Fin (n+1) → L}

include hb hm hl in
/-- Resolve the two heads of the extended suffix directly in the input memory.
The effect accounts for the identity fill, earlier swaps and the current prefix. -/
private theorem value_spec (hn : n+1 ≤ u.k) (hj : j < n)
    (row : m.nat (2*rowSlot) = n)
    (ha : ∀ i, entry ℕ m (base u.k 9 + i.val) = (index (old i)).val)
    (hb' : ∀ i, entry ℕ m (base u.k 11 + i.val) = (index (new i)).val)
    (e : Effect u.k 2 {13, 14} ∅ m z) (counter : z.nat (2*roundSlot) = j)
    (hf : Forward u z (remap (suffix (Fin.tail new) hj.le) (suffix old hj.le)))
    (x : L) (hx : z.nat (2*fillSlot) = (index x).val) :
    Reads u z () 4 B value (index (remap (suffix (Fin.tail new) (Nat.succ_le_of_lt hj))
      (suffix old (Nat.succ_le_of_lt hj)) x)).val := by
  have layout := (bounds hb).1
  have hk : 1 ≤ u.k := by omega
  have len := vector_le hn
  have r := (e.namedN rowSlot (by decide)).trans row
  have hp : Reads u z () 4 B position (n-j) :=
    ⟨⟨(by decide : rowSlot < 4), (by decide : roundSlot < 4),
      counter.trans_le (hj.le.trans ((Nat.le_succ n).trans (len.trans (W_le layout))))⟩,
      congrArg₂ Nat.sub r counter⟩
  let t : Fin n := ⟨n-(j+1)+0, by omega⟩
  have hnew : Reads u z () 4 B position t.succ.val :=
    ⟨hp.ok, hp.eval.trans (by simp only [t, Fin.val_succ]; omega)⟩
  have hold : Reads u z () 4 B position.pred t.val :=
    ⟨⟨hp.ok, trivial⟩, by
      change position.eval u z () - 1 = t.val
      rw [hnew.eval, Fin.val_succ, Nat.add_sub_cancel]⟩
  have i := e.lookupN hk layout (i := 11) (by decide) (by decide) hnew
    (t.succ.isLt.trans_le len)
  have k := e.lookupN hk layout (i := 9) (by decide) (by decide) hold
    (t.isLt.trans_le ((Nat.le_succ n).trans len))
  rw [hb' t.succ] at i
  rw [ha t] at k
  apply ArrayLabelRead.remap_spec layout hm hl _ i k (scalar_spec (by decide) hx)
  rwa [tail_suffix, tail_suffix]

include hb hm hl in
/-- Compute the remap of the paired vectors. The newest label at index zero
has no old partner. No label distinctness or initial scratch values are needed. -/
theorem command_spec (hn : n+1 ≤ u.m) (row : m.nat (2*rowSlot) = n)
    (ha : ∀ i, entry ℕ m (base u.k 9 + i.val) = (index (old i)).val)
    (hb' : ∀ i, entry ℕ m (base u.k 11 + i.val) = (index (new i)).val) :
    Runs u B 2 {13, 14} ∅ m command ∧
      Forward u (command.run u m) (remap (Fin.tail new) old) := by
  have len := hn.trans (hm.trans_le hl)
  have hk : 1 ≤ u.k := by omega
  obtain ⟨init, identity⟩ := start_spec (m := m) hb hm hl hk
  have read : Reads u (start.run u m) () 4 B lengthE n :=
    scalar_spec (by decide) ((init.effect.namedN rowSlot (by decide)).trans row)
  have nb := (vector_le (Nat.le_of_succ_le len)).trans (W_le (bounds hb).1)
  let I := fun (j : ℕ) (a : Mem) ↦ ∀ h : j ≤ n,
    Forward u a (remap (suffix (Fin.tail new) h) (suffix old h))
  have beginLoop : ∀ a, Frame 4 (4+lengthE.extra+1) (start.run u m) a →
      Effect u.k 2 {13, 14} ∅ (start.run u m) (a.putN (2*roundSlot) 0) →
      I 0 (a.putN (2*roundSlot) 0) := by
    intro a fr _ h
    rw [ArrayLabelRead.remap_zero]
    exact forward_frame (forward_frame identity fr) (Frame.putN a roundSlot 0)
  obtain ⟨loop, finish, _⟩ := Runs.traverse (body := step) (by decide : roundSlot < 4)
    read nb (bounds hb).2.1.2 I beginLoop (by
      intro j hj a count inv e
      have prior := init.effect.trans e
      obtain ⟨run, next⟩ := step_spec (m := a) hb hm hl hk
        (remap (suffix (Fin.tail new) (Nat.succ_le_of_lt hj))
          (suffix old (Nat.succ_le_of_lt hj))) (by
          intro x z part hx
          have keep : Forward u z (remap (suffix (Fin.tail new) hj.le) (suffix old hj.le)) :=
            fun l ↦ (part.tableN 13 (by decide) (by decide) _
              ((index l).isLt.trans_le (vector_le hl))).trans (inv hj.le l)
          exact value_spec hb hm hl len hj row ha hb'
            (prior.trans (part.weaken (by decide) (by decide) le_rfl))
            ((part.namedN roundSlot (by decide)).trans count) keep x hx)
      exact ⟨run.weaken (by decide) le_rfl le_rfl,
        (run.effect.namedN roundSlot (by decide)).trans count,
        fun _ ↦ forward_frame next (Frame.putN _ roundSlot _)⟩)
  refine ⟨init.trans loop, ?_⟩
  rw [command, Stmt.run]
  simpa only [suffix_all] using finish le_rfl

end OnlineMetricMatching.PathAllocation.ArrayRemap
