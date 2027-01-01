module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsFrame

/-!
# One signed unit

The sign is a program literal. Each branch uses just one table read and
one successor on the stored value.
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

def bank (plus : Bool) (q : ℕ) := if plus then q else q+1

def target (plus : Bool) (base count idx x : NatExpr) : NatExpr :=
  let q := address base count idx x
  if plus then q else q.succ

def inc (q : NatExpr) := (Expr.table ℕ q).succ

def add (s : ℕ) (plus : Bool) (base count idx x : NatExpr) : Stmt :=
  let q := target plus base count idx x
  (inc q).store s q

def addRoom (s b : ℕ) (plus : Bool) (base count idx x : NatExpr) : Prop :=
  let q := target plus base count idx x
  Room s b q (inc q)

def bump (st : EnsembleScript.State D X n) (plus : Bool) (i : Fin D) (x : X) :
    EnsembleScript.State D X n :=
  { st with rows := fun j y ↦ st.rows j y +
      if j = i ∧ y = x then (if plus then 1 else -1) else 0 }

variable {i : Fin D} {x : X} {plus : Bool}

theorem bump_rep (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (w : Stored s (bank plus (cell rb i x))
      (entry ℕ a (bank plus (cell rb i x)) + 1) a m) :
    Rep rb tb m (bump st plus i x) := by
  constructor
  · intro j y
    change value m (cell rb j y) = st.rows j y + _
    rw [← p.rows]
    by_cases same : j = i ∧ y = x
    · obtain ⟨rfl, rfl⟩ := same
      unfold value
      cases plus
      · simp only [bank, Bool.false_eq_true, ↓reduceIte] at w
        rw [w.value, w.keep.outside _ (Nat.ne_of_lt (Nat.lt_succ_self _))]
        simp
        omega
      · simp only [bank, ↓reduceIte] at w
        rw [w.value, w.keep.outside _ (Nat.ne_of_gt (Nat.lt_succ_self _))]
        simp
        omega
    have ne : offset j y ≠ offset i x := fun e ↦ same (offset_inj e)
    have away (q : ℕ) (h : q = cell rb j y ∨ q = cell rb j y + 1) :
        q ≠ bank plus (cell rb i x) := by
      unfold bank cell at *
      split <;> omega
    unfold value
    rw [w.keep.outside _ (away _ (.inl rfl)), w.keep.outside _ (away _ (.inr rfl))]
    simp [same]
  · intro j
    have h := f.apart i x j
    exact (w.keep.outside _ (by unfold bank; split <;> omega)).trans (p.tokens j)

/-- Exact write, usable before an entire state representation is available. -/
theorem add_store (f : Fits X D n rb tb b)
    {base count idx y : NatExpr}
    (h₀ : Reads u a () s b base rb) (hc : Reads u a () s b count (size (α := X)))
    (hi : Reads u a () s b idx i.val) (hx : Reads u a () s b y (site x))
    (room : addRoom s b plus base count idx y) :
    let c := add s plus base count idx y
    c.Safe u b a ∧ Stored s (bank plus (cell rb i x))
      (entry ℕ a (bank plus (cell rb i x)) + 1) a (c.run u a) := by
  have e := address_spec f h₀ hc hi hx
  let q := target plus base count idx y
  let k := bank plus (cell rb i x)
  have read : Reads u a () s b q k := by
    cases plus
    · exact ⟨⟨e.ok, trivial⟩, congrArg (· + 1) e.eval⟩
    · exact e
  have addr : 2*k+1 ≤ b := by
    have := f.addr i x
    unfold k bank
    split <;> omega
  have val : Reads u a () s b (inc q) (entry ℕ a k + 1) := by
    refine ⟨⟨⟨read.ok, by rw [read.eval]; exact addr⟩, trivial⟩, ?_⟩
    change entry ℕ a (q.eval u a ()) + 1 = _
    rw [read.eval]
  exact store_spec read val addr room

theorem add_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    {base count idx y : NatExpr}
    (h₀ : Reads u a () s b base rb) (hc : Reads u a () s b count (size (α := X)))
    (hi : Reads u a () s b idx i.val) (hx : Reads u a () s b y (site x))
    (room : addRoom s b plus base count idx y) :
    let c := add s plus base count idx y
    c.Safe u b a ∧ Rep rb tb (c.run u a) (bump st plus i x) ∧
      Keeps s (· ≠ bank plus (cell rb i x)) a (c.run u a) := by
  obtain ⟨safe, w⟩ := add_store f h₀ hc hi hx room
  exact ⟨safe, bump_rep f p w, w.keep⟩

end OnlineMetricMatching.PathAllocation.ArrayRows
