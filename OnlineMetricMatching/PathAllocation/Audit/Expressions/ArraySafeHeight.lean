module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeHeightCore

/-!
# Recoverable scalar and branch expressions

The `Recover` lemmas reconstruct the semantic hypotheses from the executed
instructions, including bounds on input indices and nonzero denominators.
The `CodeTame` lemmas rebuild each expression with the witnesses of its
operands. Neither a value equality nor a precondition equality between
two specifications of the same code is needed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {Γ : Scope} {α β : Type} [Bank α] [Bank β] {s : ℕ}

namespace Recover

theorem scalar {i : ℕ} (hi : i < s) : Recover s (Expr.scalar (Γ := Γ) ℕ i) :=
  fun _ _ _ ↦ hi

theorem idx : Recover s (Expr.idx (Γ := Γ)) := fun _ _ _ ↦ trivial

theorem index (α : Type) [Bank α] : Recover s (Expr.index (Γ := Γ) α) :=
  fun _ _ _ ↦ trivial

theorem acc (α : Type) [Bank α] : Recover s (Expr.acc (Γ := Γ) α) :=
  fun _ _ _ ↦ trivial

theorem lift {x : Expr Γ α} (h : Recover s x) (β : Type) [Bank β] :
    Recover s (x.lift β) := by
  intro u a v b loc t m r room safe
  exact h (v := v.1) (loc := loc.1) ⟨r.le, r.base, r.locals.1⟩ room safe

theorem outer {x : Expr Γ α} (h : Recover s x) : Recover s x.outer := by
  intro u a v b loc t m r room safe
  exact h (v := v.1) (loc := loc.1) ⟨r.le, r.base, r.locals.1⟩ room safe

theorem summand {x : Expr Γ.indexed α} (h : Recover s x) : Recover s x.summand := by
  intro u a v b loc t m r room safe
  exact h (v := (v.1, v.2.1)) (loc := (loc.1, loc.2.1))
    ⟨r.le, r.base, r.locals.1, r.locals.2.1, r.locals.2.2.2.1⟩ room safe

theorem lit (j : ℕ) : Recover s (Expr.lit (Γ := Γ) j) := by
  intro u a v b loc t m _ _ safe
  simp only [Expr.lit, Expr.atom, Stmt.Safe] at safe
  exact safe.2

theorem k : Recover s (Expr.k (Γ := Γ)) := fun _ _ _ ↦ trivial
theorem m : Recover s (Expr.m (Γ := Γ)) := fun _ _ _ ↦ trivial
theorem n : Recover s (Expr.n (Γ := Γ)) := fun _ _ _ ↦ trivial

/-- Invert postprocessing in the state that contains the evaluated index. -/
theorem mapSlot {x : Expr Γ ℕ} {f : Input → ℕ → α} {P : Input → ℕ → ℕ → Prop}
    {c : ℕ → Stmt}
    {step : ∀ u b t a, 2*t ≤ b → P u (a.nat (2*t)) b →
      Result u b t (t+1) a (f u (a.nat (2*t))) (c t)}
    (h : Recover s x) (last : ∀ u b z t, (c t).Safe u b z → P u (z.nat (2*t)) b) :
    Recover s (x.mapSlot f P c step) := by
  intro u a v b loc t z r room safe
  simp only [Expr.mapSlot, Stmt.Safe] at safe
  have ox := h r room safe.1
  have eq : ((x.code loc t).run u z).nat (2*t) = x.eval u a v := (x.spec r ox room).value
  have valid := last u b _ t safe.2
  rw [eq] at valid
  exact ⟨ox, valid⟩

variable {x : Expr Γ ℕ}

theorem cast (h : Recover s x) : Recover s x.cast := by
  apply mapSlot h
  intros
  trivial

theorem succ (h : Recover s x) : Recover s x.succ := by
  apply mapSlot h
  intros
  trivial

theorem pred (h : Recover s x) : Recover s x.pred := by
  apply mapSlot h
  intros
  trivial

theorem request (h : Recover s x) : Recover s x.request := by
  apply mapSlot h
  intro u b z t safe
  rw [Stmt.Safe] at safe
  exact safe.2.2

theorem metric (h : Recover s x) : Recover s x.metric := by
  apply mapSlot h
  intro u b z t safe
  rw [Stmt.Safe] at safe
  exact safe.2.2

theorem cache (h : Recover s x) : Recover s x.cache := by
  apply mapSlot h
  intro u b z t safe
  rw [Stmt.Safe] at safe
  exact safe.2.2

/-- The divisor in the final instruction is the second operand's value. -/
theorem bin {x y : Expr Γ ℝ} (op : FieldOp) (hx : Recover s x) (hy : Recover s y) :
    Recover s (Expr.bin op x y) := by
  intro u a v b loc t z r room safe
  simp only [Expr.bin, Stmt.Safe, R.Valid] at safe
  obtain ⟨ox, oy⟩ := hx.pair hy r room safe.1
  have eq := (x.pair_spec y r ox oy le_rfl room).2.2.2
  exact ⟨ox, oy, fun e hzero ↦ safe.2.2.2.2 e (eq.trans hzero)⟩

/-- The operational guard supplies safety on exactly the required branch. -/
theorem ifLE [LE α] [DecidableLE α] [Expr.Compare α] {x y : Expr Γ α}
    {yes no : Expr Γ β} (hx : Recover s x) (hy : Recover s y)
    (ht : Recover s yes) (hf : Recover s no) : Recover s (Expr.ifLE x y yes no) := by
  intro u a v b loc t z r room safe
  simp only [Expr.ifLE, Stmt.Safe] at room safe
  have budget : 2*(t+x.space y) ≤ b := by omega
  obtain ⟨ox, oy⟩ := hx.pair hy r budget safe.1
  obtain ⟨_, frame, left, right⟩ := x.pair_spec y r ox oy le_rfl budget
  have test : (Expr.Compare.test α (2*t) (2*(t+1))).holds ((x.pair y loc t).run u z) ↔
      x.eval u a v ≤ y.eval u a v := by
    rw [Expr.Compare.holds, ← left, ← right]
    rfl
  have next := r.next le_rfl frame
  exact ⟨ox, oy, fun e ↦ ht next (by omega) (safe.2.2.1 (test.mpr e)),
    fun e ↦ hf next (by omega) (safe.2.2.2 (mt test.mp e))⟩

end Recover

namespace CodeTame

variable [ScopeHeight Γ] [ValueHeight α] [ValueHeight β]

theorem scalar {i : ℕ} (hi : i < s) : CodeTame s (Expr.scalar (Γ := Γ) ℕ i) :=
  of_tame (Tame.scalar i) (Recover.scalar hi)

theorem idx : CodeTame s (Expr.idx (Γ := Γ)) :=
  of_tame Tame.idx Recover.idx

theorem index (α : Type) [Bank α] [ValueHeight α] :
    CodeTame s (Expr.index (Γ := Γ) α) :=
  of_tame (Tame.index α) (Recover.index α)

theorem acc (α : Type) [Bank α] [ValueHeight α] : CodeTame s (Expr.acc (Γ := Γ) α) :=
  of_tame (Tame.acc α) (Recover.acc α)

theorem lift {x : Expr Γ α} (h : CodeTame s x) (β : Type) [Bank β] [ValueHeight β] :
    CodeTame s (x.lift β) := by
  obtain ⟨y, eq, hy, ry⟩ := h
  exact ⟨y.lift β, fun loc t ↦ eq loc.1 t, hy.lift β, ry.lift β⟩

theorem outer {x : Expr Γ α} (h : CodeTame s x) : CodeTame s x.outer := by
  obtain ⟨y, eq, hy, ry⟩ := h
  exact ⟨y.outer, fun loc t ↦ eq loc.1 t, hy.outer, ry.outer⟩

theorem summand {x : Expr Γ.indexed α} (h : CodeTame s x) : CodeTame s x.summand := by
  obtain ⟨y, eq, hy, ry⟩ := h
  exact ⟨y.summand, fun loc t ↦ eq (loc.1, loc.2.1) t, hy.summand, ry.summand⟩

theorem lit (j : ℕ) : CodeTame s (Expr.lit (Γ := Γ) j) :=
  of_tame (Tame.lit j) (Recover.lit j)

theorem k : CodeTame s (Expr.k (Γ := Γ)) := of_tame Tame.k Recover.k
theorem m : CodeTame s (Expr.m (Γ := Γ)) := of_tame Tame.m Recover.m
theorem n : CodeTame s (Expr.n (Γ := Γ)) := of_tame Tame.n Recover.n

variable {x : Expr Γ ℕ}

theorem cast (h : CodeTame s x) : CodeTame s x.cast := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.cast, ?_, hy.cast, ry.cast⟩
  intro loc t
  simp only [Expr.cast, Expr.mapSlot, eq]

theorem succ (h : CodeTame s x) : CodeTame s x.succ := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.succ, ?_, hy.succ, ry.succ⟩
  intro loc t
  simp only [Expr.succ, Expr.mapSlot, eq]

theorem pred (h : CodeTame s x) : CodeTame s x.pred := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.pred, ?_, hy.pred, ry.pred⟩
  intro loc t
  simp only [Expr.pred, Expr.mapSlot, eq]

theorem request (h : CodeTame s x) : CodeTame s x.request := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.request, ?_, hy.request, ry.request⟩
  intro loc t
  simp only [Expr.request, Expr.mapSlot, eq]

theorem metric (h : CodeTame s x) : CodeTame s x.metric := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.metric, ?_, hy.metric, ry.metric⟩
  intro loc t
  simp only [Expr.metric, Expr.mapSlot, eq]

theorem cache (h : CodeTame s x) : CodeTame s x.cache := by
  obtain ⟨y, eq, hy, ry⟩ := h
  refine ⟨y.cache, ?_, hy.cache, ry.cache⟩
  intro loc t
  simp only [Expr.cache, Expr.mapSlot, eq]

/-- Rebuild a binary operation using the two witnesses. -/
theorem bin {x y : Expr Γ ℝ} (op : FieldOp) (hx : CodeTame s x) (hy : CodeTame s y) :
    CodeTame s (Expr.bin op x y) := by
  obtain ⟨x', ex, tx, rx⟩ := hx
  obtain ⟨y', ey, ty, ry⟩ := hy
  refine ⟨Expr.bin op x' y', ?_, Tame.bin op tx ty, Recover.bin op rx ry⟩
  intro loc t
  simp only [Expr.bin, Expr.pair, ex, ey]

/-- Witnesses for all four operands preserve the guard and both code paths. -/
theorem ifLE [LE α] [DecidableLE α] [Expr.Compare α] {x y : Expr Γ α}
    {yes no : Expr Γ β} (hx : CodeTame s x) (hy : CodeTame s y)
    (ht : CodeTame s yes) (hf : CodeTame s no) : CodeTame s (Expr.ifLE x y yes no) := by
  obtain ⟨x', ex, tx, rx⟩ := hx
  obtain ⟨y', ey, ty, ry⟩ := hy
  obtain ⟨yes', et, tt, rt⟩ := ht
  obtain ⟨no', ef, tf, rf⟩ := hf
  refine ⟨Expr.ifLE x' y' yes' no', ?_, Tame.ifLE tx ty tt tf, Recover.ifLE rx ry rt rf⟩
  intro loc t
  simp only [Expr.ifLE, Expr.pair, ex, ey, et, ef]

end CodeTame

end OnlineMetricMatching.PathAllocation.LocalArrays
