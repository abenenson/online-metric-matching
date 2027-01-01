module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirst
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayFillFrame

/-!
# Count and token arrays for one sampled row

A count is the signed difference of two natural entries. Read the two
counters independently and cast before subtracting. Only indices, never
the stored counters, are used as loop lengths.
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

def site (x : X) : ℕ := (ScanOrder.index x).val

def offset (i : Fin D) (x : X) : ℕ := i.val * size (α := X) + site x

def cell (rb : ℕ) (i : Fin D) (x : X) : ℕ := rb + 2 * offset i x

def value (a : Mem) (q : ℕ) : ℤ := (entry ℕ a q : ℤ) - entry ℕ a (q+1)

structure Rep (rb tb : ℕ) (a : Mem) (st : EnsembleScript.State D X n) : Prop where
  rows : ∀ i x, value a (cell rb i x) = st.rows i x
  tokens : ∀ j : Fin n, entry ℕ a (tb+j.val) = site (st.tokens j)

/-- Endpoints are exclusive and logical. Either order of the arrays is allowed. -/
structure Fits (X : Type) [ScanOrder X] (D n rb tb b : ℕ) : Prop where
  sep : rb + 2*(D * size (α := X)) ≤ tb ∨ tb+n ≤ rb
  rows : 2*(rb + 2*(D * size (α := X))) ≤ b
  tokens : 2*(tb+n) ≤ b
  height : D ≤ b
  count : size (α := X) ≤ b
  one : 1 ≤ b

theorem site_inj {x y : X} : site x = site y ↔ x = y :=
  ⟨fun h ↦ ScanOrder.index.injective (Fin.ext h), congrArg site⟩

theorem offset_lt (i : Fin D) (x : X) : offset i x < D * size (α := X) := by
  have h := Nat.mul_le_mul_right (size (α := X)) i.isLt
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left (ScanOrder.index x).isLt _) h

theorem offset_mono {i j : Fin D} (lt : i < j) (x y : X) : offset i x < offset j y := by
  have h := Nat.mul_le_mul_right (size (α := X)) (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left (ScanOrder.index x).isLt _)
    (h.trans (Nat.le_add_right _ _))

theorem offset_inj {i j : Fin D} {x y : X} (e : offset i x = offset j y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ((offset_mono lt x y).ne e).elim
  · exact ⟨rfl, site_inj.mp (Nat.add_left_cancel e)⟩
  · exact ((offset_mono gt y x).ne e.symm).elim

theorem Fits.addr (f : Fits X D n rb tb b) (i : Fin D) (x : X) :
    2*(cell rb i x+1)+1 ≤ b := by
  have := offset_lt i x
  have := f.rows
  unfold cell
  omega

theorem Fits.tokenAddr (f : Fits X D n rb tb b) (j : Fin n) : 2*(tb+j.val)+1 ≤ b := by
  have := f.tokens
  omega

theorem Fits.apart (f : Fits X D n rb tb b) (i : Fin D) (x : X) (j : Fin n) :
    cell rb i x + 1 < tb+j.val ∨ tb+j.val < cell rb i x := by
  have := offset_lt i x
  have := f.sep
  unfold cell
  omega

section Read

variable {Γ : Scope} {v : Γ.Val} {base count idx x : Expr Γ ℕ}

def address (base count idx x : Expr Γ ℕ) : Expr Γ ℕ :=
  let p := (idx.mul count).add x
  base.add (p.add p)

def row (base count idx x : Expr Γ ℕ) : Expr Γ ℝ :=
  let q := address base count idx x
  (Expr.table ℕ q).cast - (Expr.table ℕ q.succ).cast

def token (base idx : Expr Γ ℕ) : Expr Γ ℕ := Expr.table ℕ (base.add idx)

theorem address_spec (f : Fits X D n rb tb b) {i : Fin D} {y : X}
    (h₀ : Reads u a v s b base rb) (hc : Reads u a v s b count (size (α := X)))
    (hi : Reads u a v s b idx i.val) (hx : Reads u a v s b x (site y)) :
    Reads u a v s b (address base count idx x) (cell rb i y) := by
  have lt : site y < size (α := X) := (ScanOrder.index y).isLt
  have ip := f.height
  have cp := f.count
  have room := f.addr i y
  unfold cell at room
  have p : Reads u a v s b ((idx.mul count).add x) (offset i y) := by
    refine ⟨⟨⟨hi.ok, hc.ok, hi.eval.trans_le (by omega), hc.eval.trans_le cp⟩,
      hx.ok, hx.eval.trans_le (by omega)⟩, ?_⟩
    change idx.eval u a v * count.eval u a v + x.eval u a v = _
    rw [hi.eval, hc.eval, hx.eval]
    rfl
  refine ⟨⟨h₀.ok, ⟨p.ok, p.ok, p.eval.trans_le (by omega)⟩, ?_⟩, ?_⟩
  · change ((idx.mul count).add x).eval u a v + ((idx.mul count).add x).eval u a v ≤ b
    rw [p.eval]
    omega
  · change base.eval u a v + (((idx.mul count).add x).eval u a v +
      ((idx.mul count).add x).eval u a v) = _
    rw [h₀.eval, p.eval, cell, two_mul]

theorem row_spec (f : Fits X D n rb tb b) (rep : Rep rb tb a st) {i : Fin D} {y : X}
    (h₀ : Reads u a v s b base rb) (hc : Reads u a v s b count (size (α := X)))
    (hi : Reads u a v s b idx i.val) (hx : Reads u a v s b x (site y)) :
    Reads u a v s b (row base count idx x) (st.rows i y : ℝ) := by
  let q := address base count idx x
  have h : Reads u a v s b q (cell rb i y) := address_spec f h₀ hc hi hx
  have room := f.addr i y
  have he := h.eval
  refine ⟨⟨⟨⟨h.ok, ?_⟩, trivial⟩, ⟨⟨⟨h.ok, trivial⟩, ?_⟩, trivial⟩, by simp⟩, ?_⟩
  · change 2*q.eval u a v+1 ≤ b
    omega
  · change 2*(q.eval u a v+1)+1 ≤ b
    omega
  · change (entry ℕ a (q.eval u a v) : ℝ) - entry ℕ a (q.eval u a v+1) = _
    rw [he, ← rep.rows]
    simp [value]

theorem token_spec (f : Fits X D n rb tb b) (rep : Rep rb tb a st) {j : Fin n}
    (h₀ : Reads u a v s b base tb) (hj : Reads u a v s b idx j.val) :
    Reads u a v s b (token base idx) (site (st.tokens j)) := by
  have room := f.tokenAddr j
  refine ⟨⟨⟨h₀.ok, hj.ok, hj.eval.trans_le (by omega)⟩, ?_⟩, ?_⟩
  · change 2*(base.eval u a v + idx.eval u a v)+1 ≤ b
    rwa [h₀.eval, hj.eval]
  · change entry ℕ a (base.eval u a v + idx.eval u a v) = _
    rw [h₀.eval, hj.eval, rep.tokens]

end Read

end OnlineMetricMatching.PathAllocation.ArrayRows
