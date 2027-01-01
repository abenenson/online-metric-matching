module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeArithmeticCore
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayGuardedFoldReal
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales

/-!
# Height witnesses for counted expressions and scales

For each threshold search the witness uses the executed fold. Its height
bound does not depend on the scan reaching the mathematical threshold.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.CodeTame

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {x y count : Expr Γ ℕ} {z : Expr Γ ℝ}

theorem ratio (pos neg den : ℕ) : CodeTame s (Expr.ratio (Γ := Γ) pos neg den) :=
  bin .div (bin .sub (lit pos).cast (lit neg).cast) (lit den).cast

section Compare

variable {α : Type} [Bank α] [ValueHeight α] [LE α] [DecidableLE α] [Expr.Compare α]
  {a b : Expr Γ α}

theorem smaller (ha : CodeTame s a) (hb : CodeTame s b) : CodeTame s (a.smaller b) :=
  ifLE ha hb ha hb

theorem larger (ha : CodeTame s a) (hb : CodeTame s b) : CodeTame s (a.larger b) :=
  ifLE ha hb hb ha

theorem indicator (ha : CodeTame s a) (hb : CodeTame s b) : CodeTame s (a.indicator b) :=
  ifLE ha hb (lit 1) (lit 0)

end Compare

/-- Counting by indicators is the special case of natural summation with
a zero-or-one term. Each term is used as the count of the inner addition. -/
theorem sumN {term : Expr Γ.indexed ℕ} (hc : CodeTame s count) (ht : CodeTame s term) :
    CodeTame s (count.sumN term) :=
  hc.iterateN (lit 0) ((acc ℕ).add ht.summand)

theorem floorUpTo (hz : CodeTame s z) (hc : CodeTame s count) :
    CodeTame s (z.floorUpTo count) :=
  hc.iterateN (lit 0) (ifLE (index ℕ).succ.cast (hz.lift ℕ) (index ℕ).succ (acc ℕ))

theorem ceilUpTo (hz : CodeTame s z) (hc : CodeTame s count) :
    CodeTame s (z.ceilUpTo count) :=
  hc.iterateN (lit 0) (ifLE (hz.lift ℕ) (index ℕ).cast (acc ℕ) (index ℕ).succ)

theorem divN (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.divN y) :=
  (hx.foldN (lit 0) (ifLE (bin .mul (index ℕ).succ.cast (hy.lift ℕ).cast)
    (hx.lift ℕ).cast (index ℕ).succ (acc ℕ))).congr fun _ _ ↦ rfl

theorem modN (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.modN y) :=
  hx.sub (hy.mul (hx.divN hy))

theorem ceilLog (d : ℕ) (hx : CodeTame s x) : CodeTame s (Expr.ceilLog d x) :=
  (hx.foldN (lit 0) (ifLE (hx.lift ℕ).cast ((lit d).cast.powR (index ℕ))
    (acc ℕ) (index ℕ).succ)).congr fun _ _ ↦ rfl

theorem width : CodeTame s (Expr.width (Γ := Γ)) :=
  ((ceilLog 2 k).mul (lit 52)).succ

theorem topLevel : CodeTame s (Expr.topLevel (Γ := Γ)) :=
  ceilLog 4 ((lit 2).mul (k.mul k))

end OnlineMetricMatching.PathAllocation.LocalArrays.CodeTame
