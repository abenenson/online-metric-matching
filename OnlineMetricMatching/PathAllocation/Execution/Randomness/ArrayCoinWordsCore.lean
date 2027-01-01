module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprSums
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoins
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Reading finite words with local arrays

The address fields in `offset` already include the reserved zero level and slot.
The public `radius` and `digit` expressions take the original zero-based indices.
`word_eval` identifies the sum with Mathlib's little-endian encoding, and
`pick_eval` implements the integer quotient by an exact real division and a bounded scan.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCoinWords
open LocalArrays RunningTime.Layout

variable {Γ : Scope}

/-- Side length of each cache cube. -/
def side : Expr Γ ℕ := (Expr.lit 256).mul Expr.k.succ

/-- Flat address with bit position varying fastest. -/
def offset (r l q j : Expr Γ ℕ) : Expr Γ ℕ :=
  (((((r.mul side).add l).mul side).add q).mul side).add j

/-- Give a cache entry at position j weight zero or two to the power j.
The cache has already been clamped by the caller. -/
def term (r l q j : Expr Γ ℕ) : Expr Γ ℕ :=
  Expr.ifLE (offset r l q j).cache ((Expr.lit 1).cast / (Expr.lit 2).cast)
    (Expr.lit 0) ((Expr.lit 2).powN j)

/-- Read a binary word, including the empty word. -/
def word (r l q len : Expr Γ ℕ) : Expr Γ ℕ :=
  len.sumN (term r.outer l.outer q.outer Expr.idx)

/-- Scale the word to the requested number of outcomes. -/
def pick (r l q len count : Expr Γ ℕ) : Expr Γ ℕ :=
  Expr.floorUpTo (((word r l q len).cast * count.cast) / ((Expr.lit 2).powN len).cast)
    count

/-- Ensemble row in a run. -/
def ensemble (r width : Expr Γ ℕ) : Expr Γ ℕ :=
  pick r (Expr.lit 0) (Expr.lit 0) width (Expr.k.powN (Expr.lit 32))

/-- Radius index at hierarchy level i. -/
def radius (r i : Expr Γ ℕ) : Expr Γ ℕ :=
  word r i.succ (Expr.lit 0) ((Expr.lit 2).mul i.pred)

/-- Permutation digit j at hierarchy level i. -/
def digit (r i j width : Expr Γ ℕ) : Expr Γ ℕ :=
  pick r i.succ j.succ width j.succ

/-- Arithmetic address on natural fields. -/
def address (k r l q j : ℕ) : ℕ :=
  ((r * stride k + l) * stride k + q) * stride k + j

variable {u : Input} {a : Mem} {v : Γ.Val} {r l q len count : Expr Γ ℕ}

/-- The expression computes the flat address. -/
theorem offset_eval (j : Expr Γ ℕ) :
    (offset r l q j).eval u a v = address u.k (r.eval u a v) (l.eval u a v)
      (q.eval u a v) (j.eval u a v) := rfl

/-- Threshold rule for a machine cache value. -/
def readBit (x : ℝ) : Fin 2 := if x ≤ 1/2 then 0 else 1

/-- The low-order bit occupies the first address. -/
theorem term_eval (j : Expr Γ ℕ) :
    (term r l q j).eval u a v =
      (readBit (u.cache ((offset r l q j).eval u a v))).val * 2 ^ j.eval u a v := by
  change (if u.cache _ ≤ (↑(1 : ℕ) : ℝ) / ↑(2 : ℕ) then 0 else 2 ^ j.eval u a v) = _
  rw [Nat.cast_one, Nat.cast_ofNat, readBit]
  split <;> simp

/-- The clamped cache word starting at the specified fields. -/
def cacheWord (u : Input) (r l q d : ℕ) (j : Fin d) : Fin 2 :=
  readBit (u.cache (address u.k r l q j.val))

/-- This also proves the orientation at bit zero directly from the defining sum. -/
theorem word_eval :
    (word r l q len).eval u a v = (finFunctionFinEquiv
      (cacheWord u (r.eval u a v) (l.eval u a v) (q.eval u a v) (len.eval u a v))).val := by
  change (∑ j ∈ Finset.range (len.eval u a v),
    (term r.outer l.outer q.outer Expr.idx).eval u a (v, j)) = _
  rw [← Fin.sum_univ_eq_sum_range, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact term_eval (Γ := Γ.indexed) (r := r.outer) (l := l.outer) (q := q.outer)
    (u := u) (a := a) (v := (v, j.val)) Expr.idx

/-- Every evaluated word fits the indicated number of bits. -/
theorem word_lt : (word r l q len).eval u a v < 2 ^ len.eval u a v := by
  rw [word_eval]
  exact Fin.isLt _

/-- Evaluation agrees with the finite bins, including their exact boundary convention. -/
theorem pick_eval (hm : 0 < count.eval u a v) :
    (pick r l q len count).eval u a v = (FiniteCoins.bin hm (finFunctionFinEquiv
      (cacheWord u (r.eval u a v) (l.eval u a v) (q.eval u a v) (len.eval u a v)))).val := by
  change min (count.eval u a v)
    ⌊(↑((word r l q len).eval u a v) * ↑(count.eval u a v) : ℝ) /
      ↑(2 ^ len.eval u a v : ℕ)⌋₊ = _
  rw [← Nat.cast_mul, Nat.floor_div_eq_div, word_eval]
  exact min_eq_right (Fin.isLt (FiniteCoins.bin hm _)).le

end OnlineMetricMatching.PathAllocation.ArrayCoinWords
