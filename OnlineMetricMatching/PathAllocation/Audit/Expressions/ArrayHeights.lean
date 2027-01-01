module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayHeightsFold

/-!
# Height bounds for table expressions, arithmetic, sums and powers

Apply `Tame` rules from the outside of an expression inwards. The additional
real-loop rule `StepAt.bin` handles a single operation on the accumulator
and an independently computed operand. This covers sums and powers without
an assumption on the heights of intermediate results.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

open Heights
variable {Γ : Scope} [ScopeHeight Γ] {α β : Type}
  [Bank α] [ValueHeight α] [Bank β] [ValueHeight β]

/-- Replacing the fold recurrence by its closed form retains the bound. -/
theorem Tame.iterate {count : Expr Γ ℕ} {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    {f : Input → Mem → Γ.Val → ℕ → α} {P : Input → Mem → Γ.Val → ℕ → ℕ → Prop}
    {init : ∀ u a v, seed.eval u a v = f u a v 0}
    {step : ∀ u a v j, body.eval u a (v, j, f u a v j) = f u a v (j+1)}
    {valid : ∀ u a v s b, P u a v s b →
      seed.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ j < count.eval u a v, body.ok u a (v, j, f u a v j) s b}
    (h : Tame (count.fold seed body)) : Tame (count.iterate seed body f P init step valid) := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  obtain ⟨hs, hc, len, good⟩ := valid u a v s b ok
  have e : ∀ j < count.eval u a v, body.eval u a (v, j, f u a v j) = f u a v (j+1) :=
    fun j _ ↦ step u a v j
  have h := g hb le r (Expr.fold_ok (f u a v) (init u a v) e hs hc len good) room orig ctx src
  rw [Expr.fold_eval (f u a v) (init u a v) e] at h
  exact h

/-- The accumulator is read exactly once. The second operand sees only
the outer scope and the index, so its allowance does not depend on K. -/
theorem StepAt.bin {term : Expr Γ.indexed ℝ} {p : ℕ → ℕ} (op : FieldOp)
    (ht : TameAt term p) :
    StepAt (Expr.bin op (Expr.acc ℝ) term.summand) (fun L ↦ p L+1) := by
  intro L K b u a v j x s loc t m hb le r ok room orig ctx small src
  let acc := Expr.acc (Γ := Γ) ℝ
  change 2*(t+acc.space term.summand) ≤ b at room
  have budget : 2*(t+acc.extra) ≤ b := by unfold Expr.space at room; omega
  have second : 2*(t+1+term.summand.extra) ≤ b := by unfold Expr.space at room; omega
  have f := (acc.spec (u := u) r ok.1 budget).frame
  have next := r.next (t' := t+1) (by omega) f
  have ready : Ready (Γ := Γ.indexed) a (v,j) s (loc.1,loc.2.1) (t+1)
      ((acc.code loc t).run u m) :=
    ⟨next.le, next.base, next.locals.1, next.locals.2.1, next.locals.2.2.2.1⟩
  simp only [Expr.bin, Expr.pair, Stmt.checks] at src ⊢
  obtain ⟨ty, wy⟩ := ht hb le ready ok.2.1 second orig ctx src.1.2
  have val := Heights.field op small ty ok.2.2
  rw [add_assoc] at val
  obtain ⟨_, _, ex, ey⟩ := acc.pair_spec term.summand r ok.1 ok.2.1 le_rfl room
  have wx : (acc.code loc t).checks (writes K) u m := by
    apply ValueHeight.copy
    change Fits K (slot ℝ m loc.2.2)
    rw [r.locals.2.2.2.2]
    exact small
  refine ⟨val, ⟨writes_mono wx (by omega), writes_mono wy (by omega)⟩, ?_⟩
  have vx : slot ℝ ((acc.pair term.summand loc t).run u m) t = x := ex
  have vy : slot ℝ ((acc.pair term.summand loc t).run u m) (t+1) =
      term.eval u a (v,j) := ey
  rw [← vx, ← vy] at val
  exact val

namespace Tame

variable {x y count : Expr Γ ℕ}

theorem add (hx : Tame x) (hy : Tame y) : Tame (x.add y) := by
  apply iterate
  exact foldN hy hx (acc ℕ).succ

theorem sub (hx : Tame x) (hy : Tame y) : Tame (x.sub y) := by
  apply iterate
  exact foldN hy hx (acc ℕ).pred

theorem mul (hx : Tame x) (hy : Tame y) : Tame (x.mul y) := by
  apply iterate
  exact foldN hy (lit 0) ((acc ℕ).add (hx.lift ℕ))

theorem powN (hx : Tame x) (hc : Tame count) : Tame (x.powN count) := by
  apply iterate
  exact foldN hc (lit 1) ((acc ℕ).mul (hx.lift ℕ))

theorem address (h : Tame x) : Tame x.address := by
  obtain ⟨p, hp, g⟩ := (h.add h).succ
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  have := ok.2
  exact g hb le r ⟨⟨ok.1, ok.1, by omega⟩, trivial⟩ room orig ctx src

theorem table (α : Type) [Bank α] [ValueHeight α] (h : Tame x) :
    Tame (Expr.table α x) := by
  obtain ⟨p, hp, g⟩ := h.address.readOdd α
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  exact g hb le r ⟨ok, ok.2, _, rfl⟩ room orig ctx src

theorem ratio (pos neg den : ℕ) : Tame (Expr.ratio (Γ := Γ) pos neg den) :=
  bin .div (bin .sub (lit pos).cast (lit neg).cast) (lit den).cast

theorem sumN {term : Expr Γ.indexed ℕ} (hc : Tame count) (ht : Tame term) :
    Tame (count.sumN term) := by
  apply iterate
  exact foldN hc (lit 0) ((acc ℕ).add ht.summand)

theorem sum {term : Expr Γ.indexed ℝ} (hc : Tame count) (ht : Tame term) :
    Tame (count.sum term) := by
  obtain ⟨p, hp, g⟩ := ht
  apply iterate
  exact fold hc (lit 0).cast (hp.add (Poly.const 1)) (StepAt.bin .add g)

theorem powR {z : Expr Γ ℝ} (hz : Tame z) (hc : Tame count) :
    Tame (z.powR count) := by
  obtain ⟨p, hp, g⟩ := hz.outer
  apply iterate
  exact fold hc (lit 1).cast (hp.add (Poly.const 1)) (StepAt.bin .mul g)

theorem floorUpTo {z : Expr Γ ℝ} (hz : Tame z) (hc : Tame count) :
    Tame (z.floorUpTo count) := by
  apply iterate
  exact foldN hc (lit 0) (ifLE (index ℕ).succ.cast (hz.lift ℕ) (index ℕ).succ (acc ℕ))

end Tame

end OnlineMetricMatching.PathAllocation.LocalArrays
