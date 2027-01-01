module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprSums
public import Mathlib.Data.Nat.Log

/-!
# Bounded scale arithmetic

`ceilLog` and `divN` locate a threshold by comparing real powers or products.
Only the search index and the answer need natural registers. The same search
invariant gives `ceilUpTo`, the companion of `floorUpTo`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Expr

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- Search for a natural threshold. After j tests the accumulator is the smaller
of j and the answer. The loop body only has to meet this invariant on valid inputs. -/
def scanTo (count : Expr Γ ℕ) (body : Expr (Γ.push ℕ) ℕ)
    (answer : Input → Mem → Γ.Val → ℕ) (P : Input → Mem → Γ.Val → ℕ → ℕ → Prop)
    (valid : ∀ u a v s b, P u a v s b →
      count.ok u a v s b ∧ count.eval u a v ≤ b ∧ answer u a v ≤ count.eval u a v ∧
      ∀ j < count.eval u a v, body.ok u a (v, j, min j (answer u a v)) s b ∧
        body.eval u a (v, j, min j (answer u a v)) = min (j+1) (answer u a v)) :
    Expr Γ ℕ where
  eval := answer
  ok := P
  extra := (count.fold (lit 0) body).extra
  code := (count.fold (lit 0) body).code
  spec := by
    intro u a v s b p t m r ok room
    obtain ⟨hc, len, bound, step⟩ := valid u a v s b ok
    let f := fun j ↦ min j (answer u a v)
    have init : (lit (Γ := Γ) 0).eval u a v = f 0 := (Nat.zero_min _).symm
    have next : ∀ j < count.eval u a v, body.eval u a (v, j, f j) = f (j+1) :=
      fun j hj ↦ (step j hj).2
    have g := (count.fold (lit 0) body).spec r
      (fold_ok f init next (Nat.zero_le _) hc len fun j hj ↦ (step j hj).1) room
    rw [fold_eval f init next, show f (count.eval u a v) = _ from min_eq_right bound] at g
    exact g

/-- Least exponent whose power covers the input. Even the final power is
computed in the real bank, so no loop length depends on the power itself. -/
def ceilLog (d : ℕ) (x : Expr Γ ℕ) : Expr Γ ℕ :=
  scanTo x
    (ifLE (x.lift ℕ).cast ((lit d).cast.powR (index ℕ)) (acc ℕ) (index ℕ).succ)
    (fun u a v ↦ Nat.clog d (x.eval u a v))
    (fun u a v s b ↦ x.ok u a v s b ∧ x.eval u a v ≤ b ∧ 1 < d ∧ d ≤ b) (by
      rintro u a v s b ⟨hx, len, hd, db⟩
      refine ⟨hx, len, Nat.clog_le_of_le_pow (Nat.lt_pow_self hd).le, ?_⟩
      intro j hj
      refine ⟨⟨⟨hx, trivial⟩, ⟨by omega, ⟨db, trivial⟩, trivial, hj.le.trans len⟩,
        fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩, ?_⟩
      change (if (x.eval u a v : ℝ) ≤ (d : ℝ) ^ j then min j _ else j+1) = _
      simp only [← Nat.cast_pow, Nat.cast_le, ← Nat.clog_le_iff_le_pow hd]
      split <;> omega)

/-- The logarithm is exact also at zero and one. -/
theorem ceilLog_eval (d : ℕ) (x : Expr Γ ℕ) :
    (ceilLog d x).eval u a v = Nat.clog d (x.eval u a v) := rfl

/-- The input and base suffice as bounds for all internal counts and literals. -/
theorem ceilLog_ok (d : ℕ) (x : Expr Γ ℕ) (hx : x.ok u a v s b)
    (len : x.eval u a v ≤ b) (hd : 1 < d) (db : d ≤ b) :
    (ceilLog d x).ok u a v s b := ⟨hx, len, hd, db⟩

/-- Test whether the next multiple still fits, using a real product. -/
def divN (x y : Expr Γ ℕ) : Expr Γ ℕ :=
  scanTo x
    (ifLE ((index ℕ).succ.cast * (y.lift ℕ).cast) (x.lift ℕ).cast (index ℕ).succ (acc ℕ))
    (fun u a v ↦ x.eval u a v / y.eval u a v)
    (fun u a v s b ↦ x.ok u a v s b ∧ y.ok u a v s b ∧ x.eval u a v ≤ b ∧
      0 < y.eval u a v ∧ y.eval u a v ≤ b) (by
      rintro u a v s b ⟨hx, hy, len, pos, _⟩
      refine ⟨hx, len, Nat.div_le_self .., ?_⟩
      intro j _
      refine ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨hy, trivial⟩, by intro e; cases e⟩,
        ⟨hx, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩, ?_⟩
      change (if (↑(j+1 : ℕ) : ℝ) * y.eval u a v ≤ (x.eval u a v : ℝ)
        then j+1 else min j _) = _
      simp only [← Nat.cast_mul, Nat.cast_le, ← Nat.le_div_iff_mul_le pos]
      split <;> omega)

/-- Natural quotient. -/
theorem divN_eval (x y : Expr Γ ℕ) :
    (x.divN y).eval u a v = x.eval u a v / y.eval u a v := rfl

/-- Safety for a positive divisor with both operands bounded. -/
theorem divN_ok (x y : Expr Γ ℕ) (hx : x.ok u a v s b) (hy : y.ok u a v s b)
    (len : x.eval u a v ≤ b) (pos : 0 < y.eval u a v) (bound : y.eval u a v ≤ b) :
    (x.divN y).ok u a v s b := ⟨hx, hy, len, pos, bound⟩

/-- Subtract the greatest multiple of the divisor that fits in the dividend. -/
def modN (x y : Expr Γ ℕ) : Expr Γ ℕ := x.sub (y.mul (x.divN y))

/-- Natural remainder. -/
theorem modN_eval (x y : Expr Γ ℕ) :
    (x.modN y).eval u a v = x.eval u a v % y.eval u a v := by
  change x.eval u a v - y.eval u a v * (x.eval u a v / y.eval u a v) = _
  exact Nat.sub_eq_of_eq_add (Nat.mod_add_div ..).symm

/-- Forming and subtracting the multiple uses no additional budget. -/
theorem modN_ok (x y : Expr Γ ℕ) (hx : x.ok u a v s b) (hy : y.ok u a v s b)
    (len : x.eval u a v ≤ b) (pos : 0 < y.eval u a v) (bound : y.eval u a v ≤ b) :
    (x.modN y).ok u a v s b :=
  ⟨hx, ⟨hy, divN_ok x y hx hy len pos bound, bound, (Nat.div_le_self ..).trans len⟩,
    (Nat.mul_div_le ..).trans len⟩

/-- A real upper bound suffices for exact natural floor, including equality. -/
theorem floorUpTo_eval_of_le (x : Expr Γ ℝ) (count : Expr Γ ℕ)
    (bound : x.eval u a v ≤ count.eval u a v) :
    (x.floorUpTo count).eval u a v = ⌊x.eval u a v⌋₊ :=
  floorUpTo_eval x count (Nat.floor_le_of_le bound)

/-- Safety of the floor search depends only on the operands and search length. -/
theorem floorUpTo_ok (x : Expr Γ ℝ) (count : Expr Γ ℕ) (hx : x.ok u a v s b)
    (hc : count.ok u a v s b) (len : count.eval u a v ≤ b) :
    (x.floorUpTo count).ok u a v s b := ⟨hc, len, hx⟩

/-- Capped natural ceiling. Advance at index j precisely when j is strictly below x. -/
def ceilUpTo (x : Expr Γ ℝ) (count : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate count (lit 0)
    (ifLE (x.lift ℕ) (index ℕ).cast (acc ℕ) (index ℕ).succ)
    (fun u a v j ↦ min j ⌈x.eval u a v⌉₊)
    (fun u a v s b ↦ count.ok u a v s b ∧ count.eval u a v ≤ b ∧ x.ok u a v s b)
    (fun _ _ _ ↦ (Nat.zero_min _).symm) (by
      intro u a v j
      change (if x.eval u a v ≤ (j : ℝ) then min j ⌈x.eval u a v⌉₊ else j+1) = _
      simp only [← Nat.ceil_le]
      split <;> omega) (by
      rintro u a v s b ⟨hc, len, hx⟩
      exact ⟨Nat.zero_le _, hc, len, fun _ _ ↦
        ⟨hx, ⟨trivial, trivial⟩, fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩⟩)

/-- A real upper bound suffices for exact natural ceiling, including equality. -/
theorem ceilUpTo_eval (x : Expr Γ ℝ) (count : Expr Γ ℕ)
    (bound : x.eval u a v ≤ count.eval u a v) :
    (x.ceilUpTo count).eval u a v = ⌈x.eval u a v⌉₊ :=
  min_eq_right (Nat.ceil_le.mpr bound)

/-- Safety of the ceiling search also holds when the cap truncates the answer. -/
theorem ceilUpTo_ok (x : Expr Γ ℝ) (count : Expr Γ ℕ) (hx : x.ok u a v s b)
    (hc : count.ok u a v s b) (len : count.eval u a v ≤ b) :
    (x.ceilUpTo count).ok u a v s b := ⟨hc, len, hx⟩

/-! ## Scales computed from the input size -/

/-- Width of the range of levels, as a single program for all input sizes. -/
def width : Expr Γ ℕ := ((ceilLog 2 k).mul (lit 52)).succ

/-- The highest level uses a base-four search on twice the squared size. -/
def topLevel : Expr Γ ℕ := ceilLog 4 ((lit 2).mul (k.mul k))

/-- Width evaluated at the machine's input size. -/
theorem width_eval : (width (Γ := Γ)).eval u a v = Nat.clog 2 u.k * 52 + 1 := rfl

/-- Top level evaluated at the machine's input size. -/
theorem topLevel_eval : (topLevel (Γ := Γ)).eval u a v = Nat.clog 4 (2 * u.k ^ 2) := by
  rw [sq]
  rfl

/-- A common budget for both searches, their literals and the returned values. -/
def scaleBudget (size : ℕ) : ℕ := 52 * (size + 1) + 2 * size ^ 2

private theorem clog_bound {d : ℕ} (hd : 1 < d) (size : ℕ) : Nat.clog d size ≤ size :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self hd).le

/-- Width may be used as a loop count under the same budget. -/
theorem width_le : (width (Γ := Γ)).eval u a v ≤ scaleBudget u.k := by
  rw [width_eval, scaleBudget]
  have := clog_bound (by decide : 1 < 2) u.k
  omega

/-- Top level may be used as a loop count under the same budget. -/
theorem topLevel_le : (topLevel (Γ := Γ)).eval u a v ≤ scaleBudget u.k := by
  rw [topLevel_eval, scaleBudget]
  exact (clog_bound (by decide : 1 < 4) _).trans (Nat.le_add_left ..)

/-- Safety of the width expression in every scope. -/
theorem width_ok (budget : scaleBudget u.k ≤ b) : (width (Γ := Γ)).ok u a v s b := by
  unfold scaleBudget at budget
  have size : u.k ≤ b := by omega
  have c : 52 ≤ b := by omega
  exact ⟨⟨ceilLog_ok 2 k trivial size (by decide) (by omega), c,
    (clog_bound (by decide : 1 < 2) _).trans size, c⟩, trivial⟩

/-- Safety of the top-level expression in every scope. -/
theorem topLevel_ok (budget : scaleBudget u.k ≤ b) :
    (topLevel (Γ := Γ)).ok u a v s b := by
  rw [scaleBudget, sq] at budget
  have size : u.k ≤ b := by omega
  have two : 2 ≤ b := by omega
  have square : u.k * u.k ≤ b := by omega
  have total : 2 * (u.k * u.k) ≤ b := by omega
  exact ceilLog_ok 4 ((lit 2).mul (k.mul k))
    ⟨two, ⟨trivial, trivial, size, size⟩, two, square⟩ total (by decide) (by omega)

end OnlineMetricMatching.PathAllocation.LocalArrays.Expr
