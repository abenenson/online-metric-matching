module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayGuardedFold
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeHeight

/-!
# Safe sums and real powers

A binary update uses the accumulator once. Its other operand can depend on
the index and the outer scope, which keeps the height increment independent
of the accumulator. The fold witness only requires that operand when executed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.CodeTame

open RunningTime.RAM

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {count : Expr Γ ℕ}

/-- One binary operation with an independently computed operand per iteration. -/
private theorem foldBin (op : FieldOp) {seed : Expr Γ ℝ} {term : Expr Γ.indexed ℝ}
    (hc : CodeTame s count) (hs : CodeTame s seed) (ht : CodeTame s term) :
    CodeTame s (count.fold seed (Expr.bin op (Expr.acc ℝ) term.summand)) := by
  obtain ⟨c, ec, tc, rc⟩ := hc
  obtain ⟨x, ex, tx, rx⟩ := hs
  obtain ⟨y, ey, ⟨p, hp, ty⟩, ry⟩ := ht
  refine ⟨c.fold x (Expr.bin op (Expr.acc ℝ) y.summand), Expr.fold_code ec ex ?_,
    Tame.fold tc tx (hp.add (Poly.const 1)) (StepAt.bin op ty),
    rc.fold rx (Recover.bin op (Recover.acc ℝ) ry.summand)⟩
  intro loc t
  simp only [Expr.bin, Expr.pair, Expr.summand]
  rw [ey (loc.1, loc.2.1) (t+1)]

/-- The sum uses the term only at indices below the executed count. -/
theorem sum {term : Expr Γ.indexed ℝ} (hc : CodeTame s count) (ht : CodeTame s term) :
    CodeTame s (count.sum term) :=
  (foldBin .add hc (lit 0).cast ht).congr fun _ _ ↦ rfl

/-- Repeated multiplication by a base independent of the accumulator. -/
theorem powR {x : Expr Γ ℝ} (hx : CodeTame s x) (hc : CodeTame s count) :
    CodeTame s (x.powR count) :=
  (foldBin .mul hc (lit 1).cast hx.outer).congr fun _ _ ↦ rfl

end OnlineMetricMatching.PathAllocation.LocalArrays.CodeTame
