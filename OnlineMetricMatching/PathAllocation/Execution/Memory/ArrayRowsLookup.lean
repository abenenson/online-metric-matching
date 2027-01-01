module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsFrame

/-!
# First matching token

The expression returns the token length on a miss and on an unrelated row.
Even a successful scan tests only existing entries.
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

open LocalArrays.Expr (ifLE lit idx scalar)

variable {Γ : Scope} {v : Γ.Val}

def ifEq (x y yes no : Expr Γ ℕ) := ifLE x y (ifLE y x yes no) no

theorem ifEq_spec {x y yes no : Expr Γ ℕ} {i j k l : ℕ}
    (hx : Reads u a v s b x i) (hy : Reads u a v s b y j)
    (ht : Reads u a v s b yes k) (hf : Reads u a v s b no l) :
    Reads u a v s b (ifEq x y yes no) (if i = j then k else l) := by
  refine ⟨⟨hx.ok, hy.ok, fun _ ↦ ⟨hy.ok, hx.ok, fun _ ↦ ht.ok, fun _ ↦ hf.ok⟩,
    fun _ ↦ hf.ok⟩, ?_⟩
  change (if x.eval u a v ≤ y.eval u a v then
    (if y.eval u a v ≤ x.eval u a v then yes.eval u a v else no.eval u a v)
    else no.eval u a v) = _
  rw [hx.eval, hy.eval, ht.eval, hf.eval]
  split_ifs <;> omega

def test (base src : Expr Γ ℕ) : Expr Γ.indexed ℕ :=
  ifEq (token base.outer idx) src.outer (lit 1) (lit 0)

def lookup (base len src : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.sentinel len (test base src)

def marker (j : Option (Fin n)) : ℕ := j.elim n Fin.val

def found (r : Fin D) (y : Fin n → X) (t : EnsembleScript.Move D X) : Option (Fin n) :=
  if r = t.row then EnsembleScript.scan (fun j ↦ y j = t.src) else none

theorem lookup_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    {base len src : Expr Γ ℕ} {x : X}
    (hb : Reads u a v s b base tb) (hn : Reads u a v s b len n)
    (hx : Reads u a v s b src (site x)) :
    Reads u a v s b (lookup base len src)
      (marker (EnsembleScript.scan (fun j ↦ st.tokens j = x))) := by
  have ht (j : Fin n) : Reads u a (Γ := Γ.indexed) (v, j.val) s b (test base src)
      (if st.tokens j = x then 1 else 0) := by
    have read := token_spec f p (hb.outer j.val)
      (idx := Expr.idx) (j := j) ⟨trivial, rfl⟩
    have h := ifEq_spec read (hx.outer j.val) (yes := lit 1) (no := lit 0)
      (k := 1) (l := 0) ⟨f.one, rfl⟩ ⟨Nat.zero_le _, rfl⟩
    simpa only [site_inj] using! h
  have nb : n ≤ b := by have := f.tokens; omega
  by_cases h : ∃ j, st.tokens j = x
  · rw [EnsembleScript.scan_pick h]
    exact ArrayFirst.sentinel_pick h hn nb ht
  · have miss : EnsembleScript.scan (fun j ↦ st.tokens j = x) = none := by
      have empty : ∀ l : List (Fin n), (l.find? fun j ↦ decide (st.tokens j = x)) = none := by
        intro l
        induction l with
        | nil => rfl
        | cons j l ih => simp [List.find?, not_exists.mp h j, ih]
      exact empty _
    rw [miss]
    apply ArrayFirst.sentinel_miss (fun _ ↦ False) hn nb _ (by simp)
    intro j hj
    simpa only [not_exists.mp h ⟨j,hj⟩, ↓reduceIte] using ht ⟨j,hj⟩

/-- Named input slots, which may coincide whenever their values agree. -/
structure Args where
  rb : ℕ
  tb : ℕ
  count : ℕ
  i : ℕ
  src : ℕ
  dst : ℕ
  selected : ℕ
  len : ℕ

structure Inputs (s rb tb n : ℕ) (a : Mem) (q : Args) (r : Fin D)
    (t : EnsembleScript.Move D X) : Prop where
  base : Named s a q.rb rb
  tokens : Named s a q.tb tb
  count : Named s a q.count (size (α := X))
  row : Named s a q.i t.row.val
  src : Named s a q.src (site t.src)
  dst : Named s a q.dst (site t.dst)
  selected : Named s a q.selected r.val
  len : Named s a q.len n

variable {q : Args} {r : Fin D} {t : EnsembleScript.Move D X}

theorem Inputs.through {P : ℕ → Prop} (i : Inputs s rb tb n a q r t) (k : Keeps s P a m) :
    Inputs s rb tb n m q r t :=
  ⟨i.base.through k, i.tokens.through k, i.count.through k, i.row.through k,
    i.src.through k, i.dst.through k, i.selected.through k, i.len.through k⟩

def reg (i : ℕ) : NatExpr := scalar ℕ i

def locate (q : Args) : NatExpr :=
  ifEq (reg q.selected) (reg q.i) (lookup (reg q.tb) (reg q.len) (reg q.src)) (reg q.len)

theorem locate_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (i : Inputs s rb tb n a q r t) :
    Reads u a () s b (locate q) (marker (found r st.tokens t)) := by
  have h := ifEq_spec (i.selected.read (u := u) (b := b)) i.row.read
    (lookup_spec f p i.tokens.read i.len.read i.src.read) i.len.read
  by_cases e : r = t.row
  · simpa only [found, e, ↓reduceIte] using! h
  · simpa only [found, e, show r.val ≠ t.row.val from fun he ↦ e (Fin.ext he),
      ↓reduceIte, marker, Option.elim] using! h

end OnlineMetricMatching.PathAllocation.ArrayRows
