module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprFold

/-!
# Arithmetic by finite recurrences

`Expr.iterate` exposes a recurrence with transparent mathematical semantics.
Natural arithmetic uses only literal, successor, predecessor and counted loops.
The preconditions bound the counts actually used, including intermediate powers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Expr
variable {Γ : Scope} {α : Type} [Bank α]

/-- A fold presented using a closed form for its prefix sequence. -/
def iterate (count : Expr Γ ℕ) (seed : Expr Γ α) (body : Expr (Γ.push α) α)
    (f : Input → Mem → Γ.Val → ℕ → α) (P : Input → Mem → Γ.Val → ℕ → ℕ → Prop)
    (init : ∀ u a v, seed.eval u a v = f u a v 0)
    (step : ∀ u a v j, body.eval u a (v, j, f u a v j) = f u a v (j+1))
    (valid : ∀ u a v s b, P u a v s b →
      seed.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ j < count.eval u a v, body.ok u a (v, j, f u a v j) s b) : Expr Γ α where
  eval u a v := f u a v (count.eval u a v)
  ok := P
  extra := (count.fold seed body).extra
  code := (count.fold seed body).code
  spec := by
    intro u a v s b p t m r ok room
    obtain ⟨hs, hc, hb, h⟩ := valid u a v s b ok
    have e : ∀ j < count.eval u a v, body.eval u a (v, j, f u a v j) = f u a v (j+1) :=
      fun j _ ↦ step u a v j
    have g := (count.fold seed body).spec r
      (fold_ok (f u a v) (init u a v) e hs hc hb h) room
    rw [fold_eval (f u a v) (init u a v) e] at g
    exact g

/-- Increment without a separate loop. -/
def succ (x : Expr Γ ℕ) : Expr Γ ℕ :=
  x.mapSlot (fun _ i ↦ i+1) (fun _ _ _ ↦ True)
    (fun t ↦ .setN (.direct (2*t)) (.succ (2*t))) (by
      intro u b t a h _
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putN _ _ _)

/-- Decrement, saturating at zero. -/
def pred (x : Expr Γ ℕ) : Expr Γ ℕ :=
  x.mapSlot (fun _ i ↦ i-1) (fun _ _ _ ↦ True)
    (fun t ↦ .setN (.direct (2*t)) (.pred (2*t))) (by
      intro u b t a h _
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putN _ _ _)

/-- Add by repeated increment. -/
def add (x y : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate y x (acc ℕ).succ (fun u a v j ↦ x.eval u a v + j)
    (fun u a v s b ↦ x.ok u a v s b ∧ y.ok u a v s b ∧ y.eval u a v ≤ b)
    (by intros; rfl) (by intros; rfl)
    fun _ _ _ _ _ h ↦ ⟨h.1, h.2.1, h.2.2, fun _ _ ↦ ⟨trivial, trivial⟩⟩

/-- Subtract by repeated saturated decrement. -/
def sub (x y : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate y x (acc ℕ).pred (fun u a v j ↦ x.eval u a v - j)
    (fun u a v s b ↦ x.ok u a v s b ∧ y.ok u a v s b ∧ y.eval u a v ≤ b)
    (by intros; rfl) (fun _ _ _ _ ↦ Nat.sub_sub ..)
    fun _ _ _ _ _ h ↦ ⟨h.1, h.2.1, h.2.2, fun _ _ ↦ ⟨trivial, trivial⟩⟩

/-- Multiply by repeated addition. -/
def mul (x y : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate y (lit 0) ((acc ℕ).add (x.lift ℕ)) (fun u a v j ↦ x.eval u a v * j)
    (fun u a v s b ↦ x.ok u a v s b ∧ y.ok u a v s b ∧
      x.eval u a v ≤ b ∧ y.eval u a v ≤ b)
    (fun _ _ _ ↦ (Nat.mul_zero _).symm) (fun _ _ _ _ ↦ (Nat.mul_succ ..).symm)
    fun _ _ _ _ _ h ↦ ⟨Nat.zero_le _, h.2.1, h.2.2.2, fun _ _ ↦ ⟨trivial, h.1, h.2.2.1⟩⟩

/-- Counted natural powers. Intermediate products used as loop counts are explicit. -/
def powN (x count : Expr Γ ℕ) : Expr Γ ℕ :=
  iterate count (lit 1) ((acc ℕ).mul (x.lift ℕ)) (fun u a v j ↦ x.eval u a v ^ j)
    (fun u a v s b ↦ 1 ≤ b ∧ x.ok u a v s b ∧ count.ok u a v s b ∧
      count.eval u a v ≤ b ∧ x.eval u a v ≤ b ∧
      ∀ j < count.eval u a v, x.eval u a v ^ j ≤ b)
    (fun _ _ _ ↦ (pow_zero _).symm) (fun _ _ _ _ ↦ (pow_succ ..).symm) (by
      rintro u a v s b ⟨one, hx, hc, len, base, powers⟩
      exact ⟨one, hc, len, fun j hj ↦ ⟨trivial, hx, powers j hj, base⟩⟩)

/-- Counted real powers need only a bounded exponent. -/
def powR (x : Expr Γ ℝ) (count : Expr Γ ℕ) : Expr Γ ℝ :=
  iterate count (lit 1).cast (bin .mul (acc ℝ) (x.lift ℝ)) (fun u a v j ↦ x.eval u a v ^ j)
    (fun u a v s b ↦ 1 ≤ b ∧ x.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b)
    (by intros; change (↑(1 : ℕ) : ℝ) = _; simp)
    (fun _ _ _ _ ↦ (pow_succ ..).symm) (by
      rintro u a v s b ⟨one, hx, hc, len⟩
      exact ⟨⟨one, trivial⟩, hc, len, fun _ _ ↦ ⟨trivial, hx, by intro e; cases e⟩⟩)

instance : Add (Expr Γ ℕ) := ⟨add⟩
instance : Sub (Expr Γ ℕ) := ⟨sub⟩
instance : Mul (Expr Γ ℕ) := ⟨mul⟩
instance : Pow (Expr Γ ℕ) ℕ := ⟨fun x d ↦ x.powN (lit d)⟩
instance : Add (Expr Γ ℝ) := ⟨bin .add⟩
instance : Sub (Expr Γ ℝ) := ⟨bin .sub⟩
instance : Mul (Expr Γ ℝ) := ⟨bin .mul⟩
instance : Div (Expr Γ ℝ) := ⟨bin .div⟩
instance : Pow (Expr Γ ℝ) ℕ := ⟨fun x d ↦ x.powR (lit d)⟩

/-- A signed rational constant constructed from natural literals. -/
def ratio (pos neg den : ℕ) : Expr Γ ℝ :=
  ((lit pos).cast - (lit neg).cast) / (lit den).cast

/-- Compute the odd address using only bounded increments. -/
def address (x : Expr Γ ℕ) : Expr Γ ℕ where
  eval u a v := 2*x.eval u a v+1
  ok u a v s b := x.ok u a v s b ∧ 2*x.eval u a v+1 ≤ b
  extra := (x.add x).succ.extra
  code := (x.add x).succ.code
  spec := by
    intro u a v s b p t m r ok room
    have h := ok.2
    have g := (x.add x).succ.spec r ⟨⟨ok.1, ok.1, by omega⟩, trivial⟩ room
    rw [two_mul]
    exact g

/-- Read table entry i at address 2*i+1, from the original memory. -/
def table (α : Type) [Bank α] (x : Expr Γ ℕ) : Expr Γ α where
  eval u a v := Bank.get a (2*x.eval u a v+1)
  ok := x.address.ok
  extra := (readOdd α x.address).extra
  code := (readOdd α x.address).code
  spec r h := (readOdd α x.address).spec r ⟨h, h.2, _, rfl⟩

end Expr

end OnlineMetricMatching.PathAllocation.LocalArrays
