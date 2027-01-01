module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprArithmetic

/-!
# Sums and bounded searches

A summand in `Γ.indexed` sees the index and the original scope. There is
no way to read the accumulator through this interface. Both sum constructors
evaluate definitionally to a finite sum. `Expr.floorUpTo` computes a capped
natural floor, including when the input is negative.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- Add only an index, for sums independent of the running total. -/
def Scope.indexed (Γ : Scope) : Scope where
  Val := Γ.Val × ℕ
  Loc := Γ.Loc × ℕ
  rep p v t m := Γ.rep p.1 v.1 t m ∧ p.2 < t ∧ slot ℕ m p.2 = v.2
  weaken := by
    rintro p v t m t' z h ⟨r, i, x⟩ ht f
    exact ⟨Γ.weaken r ht f, i.trans_le ht, (f.keep ℕ i).trans x⟩

namespace Expr
variable {Γ : Scope} {α : Type} [Bank α]

/-- Bound index of the innermost sum. -/
def idx : Expr Γ.indexed ℕ :=
  readAt (fun p ↦ p.2) (fun _ v ↦ v.2) (fun _ ↦ True) fun r _ ↦ r.locals.2

/-- Use an outer expression in a summand. -/
def outer (x : Expr Γ α) : Expr Γ.indexed α where
  eval u a v := x.eval u a v.1
  ok u a v := x.ok u a v.1
  extra := x.extra
  code p := x.code p.1
  spec r := x.spec ⟨r.le, r.base, r.locals.1⟩

/-- Run a summand inside a fold, ignoring the accumulator. -/
def summand (x : Expr Γ.indexed α) : Expr (Γ.push α) α where
  eval u a v := x.eval u a (v.1, v.2.1)
  ok u a v := x.ok u a (v.1, v.2.1)
  extra := x.extra
  code p := x.code (p.1, p.2.1)
  spec r := x.spec ⟨r.le, r.base, r.locals.1, r.locals.2.1, r.locals.2.2.2.1⟩

/-- Real sum over a variable range. -/
def sum (count : Expr Γ ℕ) (term : Expr Γ.indexed ℝ) : Expr Γ ℝ :=
  iterate count (lit 0).cast (bin .add (acc ℝ) term.summand)
    (fun u a v j ↦ ∑ i ∈ Finset.range j, term.eval u a (v, i))
    (fun u a v s b ↦ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ i < count.eval u a v, term.ok u a (v, i) s b)
    (by intros; change (↑(0 : ℕ) : ℝ) = _; simp)
    (by intros; rw [Finset.sum_range_succ]; rfl) (by
      rintro u a v s b ⟨hc, len, ok⟩
      exact ⟨⟨Nat.zero_le _, trivial⟩, hc, len,
        fun i hi ↦ ⟨trivial, ok i hi, by intro e; cases e⟩⟩)

/-- Natural sum. Each summand is itself used as an iteration count. -/
def sumN (count : Expr Γ ℕ) (term : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  iterate count (lit 0) ((acc ℕ).add term.summand)
    (fun u a v j ↦ ∑ i ∈ Finset.range j, term.eval u a (v, i))
    (fun u a v s b ↦ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ i < count.eval u a v, term.ok u a (v, i) s b ∧ term.eval u a (v, i) ≤ b)
    (by intros; change 0 = _; simp)
    (by intros; rw [Finset.sum_range_succ]; rfl) (by
      rintro u a v s b ⟨hc, len, ok⟩
      exact ⟨Nat.zero_le _, hc, len, fun i hi ↦ ⟨trivial, ok i hi⟩⟩)

/-- Min and max can serve as fold updates in either bank. -/
def smaller [LE α] [DecidableLE α] [Compare α] (x y : Expr Γ α) : Expr Γ α :=
  ifLE x y x y

def larger [LE α] [DecidableLE α] [Compare α] (x y : Expr Γ α) : Expr Γ α :=
  ifLE x y y x

/-- Natural indicator, also usable as a real after casting. -/
def indicator [LE α] [DecidableLE α] [Compare α] (x y : Expr Γ α) : Expr Γ ℕ :=
  ifLE x y (lit 1) (lit 0)

/-- Test successive positive integers and keep the last one at most x. -/
def floorUpTo (x : Expr Γ ℝ) (count : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate count (lit 0)
    (ifLE (index ℕ).succ.cast (x.lift ℕ) (index ℕ).succ (acc ℕ))
    (fun u a v j ↦ min j ⌊x.eval u a v⌋₊)
    (fun u a v s b ↦ count.ok u a v s b ∧ count.eval u a v ≤ b ∧ x.ok u a v s b)
    (by intros; change 0 = _; simp)
    (by
      intro u a v j
      change (if (↑(j+1 : ℕ) : ℝ) ≤ x.eval u a v then j+1 else min j ⌊x.eval u a v⌋₊) = _
      simp only [← Nat.le_floor_iff' (Nat.succ_ne_zero j)]
      split <;> omega) (by
      rintro u a v s b ⟨hc, len, ok⟩
      exact ⟨Nat.zero_le _, hc, len, fun _ _ ↦
        ⟨⟨⟨trivial, trivial⟩, trivial⟩, ok, fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩⟩)

/-- Exact floor when the scan covers the answer. -/
theorem floorUpTo_eval (x : Expr Γ ℝ) (count : Expr Γ ℕ) {u a v}
    (bound : ⌊x.eval u a v⌋₊ ≤ count.eval u a v) :
    (x.floorUpTo count).eval u a v = ⌊x.eval u a v⌋₊ :=
  min_eq_right bound

end Expr

end OnlineMetricMatching.PathAllocation.LocalArrays
