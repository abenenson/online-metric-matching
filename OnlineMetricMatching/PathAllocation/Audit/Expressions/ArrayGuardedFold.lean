module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeHeightCore

/-!
# Recovering fold preconditions from executed prefixes

The loop's safety condition refers to iterates of the compiled update.
At each such state we recover the body precondition before using the body
specification to identify the next accumulator.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {Γ : Scope} {α : Type} [Bank α] {s : ℕ}

/-- A safe fold supplies the count bound and all preconditions along its scan. -/
theorem Recover.fold {count : Expr Γ ℕ} {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    (hc : Recover s count) (hs : Recover s seed) (hb : Recover s body) :
    Recover s (count.fold seed body) := by
  intro u a v b loc t z r room safe
  simp only [Expr.fold] at room safe ⊢
  rw [Stmt.Safe, Stmt.Safe, Stmt.Safe] at safe
  obtain ⟨os, oc⟩ := hs.pair hc r (by omega) safe.1
  obtain ⟨_, f, init, len⟩ := seed.pair_spec count r os oc (le_max_left ..) room
  let w := (seed.pair count loc t).run u z
  let w₀ := w.putN (2*(t+2)) 0
  have g : Frame (t+2) (t+3) w w₀ := Frame.putN _ _ _
  have size : w₀.nat (2*(t+1)) = count.eval u a v :=
    (g.keep ℕ (i := t+1) (by omega)).trans len
  have loop : (Stmt.loop (2*(t+1)) (body.update loc t)).Safe u b w₀ := safe.2.2
  rw [Stmt.Safe, size] at loop
  refine ⟨os, oc, loop.2.1, ?_⟩
  let d := max (seed.space count) (3+body.extra)
  let I := fun (j : ℕ) (m : Mem) ↦ Frame t (t+d+1) z m ∧
    slot ℕ m (t+2) = j ∧ slot α m t = seed.scan body u a v j
  have advance (j : ℕ) (m : Mem) (h : I j m) (exec : (body.update loc t).Safe u b m) :
      body.ok u a (v, j, seed.scan body u a v j) s b ∧
      I (j+1) ((body.update loc t).run u m) := by
    obtain ⟨fr, idx, val⟩ := h
    have outer := r.next (t' := t+3) (by omega) fr
    have ready : Ready (Γ := Γ.push α) a (v, j, seed.scan body u a v j)
        s (loc, t+2, t) (t+3) m :=
      ⟨outer.le, outer.base, outer.locals, by dsimp; omega, by dsimp; omega, idx, val⟩
    rw [Expr.update, Stmt.Safe] at exec
    have ok := hb ready (by omega) exec.1
    have step := body.spec ready ok (by omega)
    have ht : 2*(t+3) ≤ b := by omega
    obtain ⟨_, hf, hn, ha⟩ := Expr.finish (u := u) ht
      ((step.frame.keep ℕ (i := t+2) (by omega)).trans idx) step.value
    rw [Expr.update, Stmt.run]
    exact ⟨ok, (fr.trans (step.frame.widen (by omega) (by unfold d; omega))).trans
      (hf.widen le_rfl (by unfold d; omega)), hn, ha⟩
  have inv (j : ℕ) (hj : j ≤ count.eval u a v) : I j (((body.update loc t).run u)^[j] w₀) := by
    induction j with
    | zero =>
      exact ⟨f.trans (g.widen (by omega) (by omega)), Function.update_self ..,
        (g.keep α (i := t) (by omega)).trans init⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (advance j _ (ih (by omega)) (loop.2.2 j hj)).2
  exact fun j hj ↦ (advance j _ (inv j hj.le) (loop.2.2 j hj)).1

/-- Compilation of a fold depends only on its three constituent programs. -/
theorem Expr.fold_code {c c' : Expr Γ ℕ} {x x' : Expr Γ α} {y y' : Expr (Γ.push α) α}
    (hc : ∀ p t, c.code p t = c'.code p t) (hx : ∀ p t, x.code p t = x'.code p t)
    (hy : ∀ p t, y.code p t = y'.code p t) (p t) :
    (c.fold x y).code p t = (c'.fold x' y').code p t := by
  simp only [fold, pair, update, hc, hx]
  rw [hy (p, t+2, t) (t+3)]

namespace CodeTame

variable [ScopeHeight Γ] {count seed : Expr Γ ℕ} {body : Expr (Γ.push ℕ) ℕ}

/-- Natural folds can use independent recoverable specifications for all three operands. -/
theorem foldN (hc : CodeTame s count) (hs : CodeTame s seed) (hb : CodeTame s body) :
    CodeTame s (count.fold seed body) := by
  obtain ⟨c, ec, tc, rc⟩ := hc
  obtain ⟨x, ex, tx, rx⟩ := hs
  obtain ⟨y, ey, ty, ry⟩ := hb
  exact ⟨c.fold x y, Expr.fold_code ec ex ey, tc.foldN tx ty, rc.fold rx ry⟩

/-- The chosen closed form and precondition of an iteration do not affect its code. -/
theorem iterateN {f : Input → Mem → Γ.Val → ℕ → ℕ} {P : Input → Mem → Γ.Val → ℕ → ℕ → Prop}
    {init : ∀ u a v, seed.eval u a v = f u a v 0}
    {step : ∀ u a v j, body.eval u a (v, j, f u a v j) = f u a v (j+1)}
    {valid : ∀ u a v s b, P u a v s b →
      seed.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ j < count.eval u a v, body.ok u a (v, j, f u a v j) s b}
    (hc : CodeTame s count) (hs : CodeTame s seed) (hb : CodeTame s body) :
    CodeTame s (count.iterate seed body f P init step valid) :=
  (hc.foldN hs hb).congr fun _ _ ↦ rfl

end CodeTame

end OnlineMetricMatching.PathAllocation.LocalArrays
