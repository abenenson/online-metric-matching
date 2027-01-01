module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayHeights

/-!
# Height bounds from execution safety

`Recover` recovers an expression precondition from safety in a ready state
with adequate room. `CodeTame` allows a different specification of the same
code to discharge this obligation. `CodeTame.writes` uses only the executed
statement and its source checks, without requiring the original precondition.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {Γ : Scope} {α β : Type} [Bank α] [Bank β] {s : ℕ}

/-- Safety implies the semantic precondition at this named-scalar frontier. -/
def Recover (s : ℕ) (y : Expr Γ α) : Prop :=
  ∀ {u a v b loc t m}, Ready (Γ := Γ) a v s loc t m → 2*(t+y.extra) ≤ b →
    (y.code loc t).Safe u b m → y.ok u a v s b

/-- Recover both operand preconditions from the safety of a pair. The second
operand is recovered in the actual post-state of the first. -/
theorem Recover.pair {x : Expr Γ α} {y : Expr Γ β} (hx : Recover s x) (hy : Recover s y)
    {u a v b loc t m} (r : Ready (Γ := Γ) a v s loc t m)
    (room : 2*(t+x.space y) ≤ b) (safe : (x.pair y loc t).Safe u b m) :
    x.ok u a v s b ∧ y.ok u a v s b := by
  rw [Expr.pair, Stmt.Safe] at safe
  unfold Expr.space at room
  have ox := hx r (by omega) safe.1
  have f := (x.spec r ox (by omega)).frame
  exact ⟨ox, hy (r.next (t' := t+1) (by omega) f) (by omega) safe.2⟩

variable [ScopeHeight Γ] [ValueHeight α]

/-- A tame specification with exactly this code and a recoverable precondition.
The witness need not have the same meaning on states outside the original domain. -/
def CodeTame (s : ℕ) (x : Expr Γ α) : Prop :=
  ∃ y : Expr Γ α, (∀ loc t, x.code loc t = y.code loc t) ∧ Tame y ∧ Recover s y

namespace CodeTame

variable {x y : Expr Γ α}

/-- Use the expression's own specification. -/
theorem of_tame (h : Tame x) (r : Recover s x) : CodeTame s x :=
  ⟨x, fun _ _ ↦ rfl, h, r⟩

/-- Transport along pointwise code equality. -/
theorem congr (h : CodeTame s x) (eq : ∀ loc t, x.code loc t = y.code loc t) :
    CodeTame s y := by
  obtain ⟨z, same, tame, recover⟩ := h
  exact ⟨z, fun loc t ↦ (eq loc t).symm.trans (same loc t), tame, recover⟩

/-- The witness supplies a fixed scratch allowance d and a height polynomial.
No bound on an initial even real cell is required. -/
theorem writes (h : CodeTame s x) :
    ∃ (d : ℕ) (p : ℕ → ℕ), RunningTime.RAM.Poly p ∧
      ∀ {L b u a v loc t m}, 1 ≤ b → b ≤ L → Ready (Γ := Γ) a v s loc t m →
        2*(t+d) ≤ b → (x.code loc t).Safe u b m →
        Heights.Original L s a → ScopeHeight.fits (Γ := Γ) L v →
        (x.code loc t).checks (Heights.sources L) u m →
        (x.code loc t).checks (Heights.writes (p L)) u m := by
  obtain ⟨y, eq, ⟨p, hp, hy⟩, recover⟩ := h
  refine ⟨y.extra, p, hp, ?_⟩
  intro L b u a v loc t m hb le r room safe orig ctx src
  rw [eq] at safe src ⊢
  exact (hy hb le r (recover r room safe) room orig ctx src).2

end CodeTame

end OnlineMetricMatching.PathAllocation.LocalArrays
