module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayGuardedFold
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeHeight

/-!
# Height witnesses for natural arithmetic and table reads

An address computation alone need only have a safe loop count. When a
table read follows, its source check also bounds the computed address.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {Γ : Scope} {s : ℕ} {x y : Expr Γ ℕ}

/-- In both banks the final copy checks the address stored in its pointer slot. -/
class ChecksIndirect (α : Type) [Bank α] : Prop where
  bound : ∀ {u b m i}, (Bank.copy α (.direct i) (.indirect i)).Safe u b m → m.nat i ≤ b

instance : ChecksIndirect ℕ where
  bound := by
    intro u b m i h
    change (Stmt.setN (.direct i) (.read (.indirect i))).Safe u b m at h
    rw [Stmt.Safe] at h
    exact h.2.2

instance : ChecksIndirect ℝ where
  bound := by
    intro u b m i h
    change (Stmt.setR (.direct i) (.read (.indirect i))).Safe u b m at h
    rw [Stmt.Safe] at h
    exact h.2.2

theorem Recover.add (hx : Recover s x) (hy : Recover s y) : Recover s (x.add y) := by
  intro u a v b loc t m r room safe
  have h := hy.fold hx (Recover.succ (Recover.acc ℕ)) r room safe
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Recover the weaker addition precondition first, so its value can be
identified in the exact state in which the indirect read is checked. -/
theorem Recover.table (α : Type) [Bank α] [ChecksIndirect α] (h : Recover s x) :
    Recover s (Expr.table α x) := by
  intro u a v b loc t m r room safe
  let z := (x.add x).succ
  change (Stmt.seq (z.code loc t) (Bank.copy α (.direct (2*t)) (.indirect (2*t)))).Safe
    u b m at safe
  rw [Stmt.Safe] at safe
  have ok := Recover.succ (Recover.add h h) r room safe.1
  have val : ((z.code loc t).run u m).nat (2*t) = x.eval u a v + x.eval u a v + 1 :=
    (z.spec r ok room).value
  refine ⟨ok.1.1, ?_⟩
  rw [two_mul, ← val]
  exact ChecksIndirect.bound (α := α) safe.2

namespace CodeTame

variable [ScopeHeight Γ]

theorem add (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.add y) :=
  hy.iterateN hx (acc ℕ).succ

theorem sub (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.sub y) :=
  hy.iterateN hx (acc ℕ).pred

theorem mul (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.mul y) :=
  hy.iterateN (lit 0) ((acc ℕ).add (hx.lift ℕ))

theorem powN (hx : CodeTame s x) (hy : CodeTame s y) : CodeTame s (x.powN y) :=
  hy.iterateN (lit 1) ((acc ℕ).mul (hx.lift ℕ))

theorem address (hx : CodeTame s x) : CodeTame s x.address :=
  (hx.add hx).succ.congr fun _ _ ↦ rfl

/-- Use the same witness for both occurrences of the index, preserving oddness. -/
theorem table (α : Type) [Bank α] [ValueHeight α] [ChecksIndirect α] (hx : CodeTame s x) :
    CodeTame s (Expr.table α x) := by
  obtain ⟨y, eq, ty, ry⟩ := hx
  refine ⟨Expr.table α y, ?_, ty.table α, ry.table α⟩
  intro loc t
  have same : (x.add x).code loc t = (y.add y).code loc t :=
    Expr.fold_code (y := (Expr.acc ℕ).succ) (y' := (Expr.acc ℕ).succ) eq eq (fun _ _ ↦ rfl) loc t
  simp only [Expr.table, Expr.readOdd, Expr.address, Expr.succ, Expr.mapSlot, same]

end CodeTame

end OnlineMetricMatching.PathAllocation.LocalArrays
