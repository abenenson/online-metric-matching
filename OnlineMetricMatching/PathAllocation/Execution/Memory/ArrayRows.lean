module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsAdd
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsToken

/-!
# Compile one ensemble move

The two successor writes are unconditional, including for a loop from a
site to itself. The selected row alone participates in token replacement.
All temporary values live in scratch starting at s.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRows

open LocalArrays
open ArraySites (Reads)
open ScanOrder (size)
open scoped Classical

variable {X : Type} [ScanOrder X] {D n rb tb s b : ℕ}
  {u : Input} {a m z : Mem} {st : EnsembleScript.State D X n}


/-- Zeroing the two banks suffices before the first token arrives. -/
theorem Rep.empty (y : Fin 0 → X)
    (zero : ∀ k < 2*(D*size (α := X)), entry ℕ a (rb+k) = 0) :
    Rep rb tb a (⟨fun _ _ ↦ 0, y⟩ : EnsembleScript.State D X 0) := by
  constructor
  · intro i x
    have := offset_lt i x
    unfold value cell
    rw [Nat.add_assoc, zero _ (by omega), zero _ (by omega)]
    simp
  · exact fun j ↦ Fin.elim0 j

def move (s : ℕ) (q : Args) : Stmt :=
  .seq (add s true (reg q.rb) (reg q.count) (reg q.i) (reg q.dst))
    (.seq (add s false (reg q.rb) (reg q.count) (reg q.i) (reg q.src))
      (updateToken s q))

structure MoveRoom (s b : ℕ) (q : Args) : Prop where
  plus : addRoom s b true (reg q.rb) (reg q.count) (reg q.i) (reg q.dst)
  minus : addRoom s b false (reg q.rb) (reg q.count) (reg q.i) (reg q.src)
  tokens : TokenRoom s b q

/-- Static scratch budget independent of slot numbers and the token length. -/
theorem MoveRoom.of_bound (q : Args) (space : 2*(s+10) ≤ b) : MoveRoom s b q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp only [addRoom, target, Bool.false_eq_true, ↓reduceIte]
  all_goals
    dsimp only [Room, address, inc, reg, hitAddr, locate, lookup, test, ifEq,
      token, ArrayFirst.sentinel, Expr.space, Expr.table, Expr.readOdd, Expr.address, Expr.succ,
      Expr.mapSlot, Expr.add, Expr.mul, Expr.iterate, Expr.fold, Expr.lift, Expr.ifLE, Expr.acc,
      Expr.lit, Expr.atom, Expr.scalar, Expr.readAt, Expr.index, Expr.idx, Expr.outer, Expr.summand]
    omega

omit [ScanOrder X] in
theorem exec_eq (r : Fin D) (st : EnsembleScript.State D X n) (t : EnsembleScript.Move D X) :
    EnsembleScript.exec r st t =
      { bump (bump st true t.row t.dst) false t.row t.src with
        tokens := EnsembleScript.token r st.tokens t } := by
  unfold EnsembleScript.exec bump
  congr 1
  funext j x
  by_cases hj : j = t.row <;>
    simp [PathAllocation.move, unitAt, hj, sub_eq_add_neg, add_assoc, apply_ite Neg.neg]

theorem Outside.ne_bank {q : ℕ} (h : Outside rb tb (2*(D*size (α := X))) n q)
    (plus : Bool) (i : Fin D) (x : X) : q ≠ bank plus (cell rb i x) := by
  have := h.1
  have := offset_lt i x
  unfold bank cell
  split <;> omega

/-- Exact simulation for an arbitrary represented state. The counts may be
negative and no relation between the token inventory and counts is needed. -/
theorem move_spec {q : Args} {r : Fin D} {t : EnsembleScript.Move D X}
    (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (i : Inputs s rb tb n a q r t) (room : MoveRoom s b q) :
    let c := move s q
    c.Safe u b a ∧ Rep rb tb (c.run u a) (EnsembleScript.exec r st t) ∧
      Keeps s (Outside rb tb (2*(D*size (α := X))) n) a (c.run u a) := by
  obtain ⟨pos, p₁, k₁⟩ := add_spec (u := u) (i := t.row) (x := t.dst) f p
    i.base.read i.count.read i.row.read i.dst.read room.plus
  have j := i.through k₁
  obtain ⟨neg, p₂, k₂⟩ := add_spec (u := u) (i := t.row) (x := t.src) f p₁
    j.base.read j.count.read j.row.read j.src.read room.minus
  obtain ⟨tok, p₃, k₃⟩ := updateToken_spec (u := u) f p₂ (j.through k₂) room.tokens
  rw [exec_eq]
  refine ⟨⟨pos, neg, tok⟩, p₃, ?_⟩
  exact (k₁.restrict (fun _ h ↦ h.ne_bank _ _ _)).trans
    ((k₂.restrict (fun _ h ↦ h.ne_bank _ _ _)).trans (k₃.restrict (fun _ h ↦ h.2)))


end OnlineMetricMatching.PathAllocation.ArrayRows
