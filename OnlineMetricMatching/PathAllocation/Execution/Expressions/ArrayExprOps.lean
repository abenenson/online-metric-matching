module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprCore

/-!
# Scalar instructions and comparisons

`Expr.mapSlot` consumes a computed index. `Expr.pair_spec` schedules two arbitrary
subexpressions. The branch precondition of `Expr.ifLE` checks only the selected arm.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Expr

variable {Γ : Scope} {α β δ : Type} [Bank α] [Bank β] [Bank δ]

/-- Read a scalar whose location is known at compile time. -/
def readAt (i : Γ.Loc → ℕ) (f : Mem → Γ.Val → α)
    (P : ℕ → Prop)
    (valid : ∀ {a : Mem} {v s p t m}, Ready (Γ := Γ) a v s p t m → P s →
      i p < t ∧ slot α m (i p) = f a v) : Expr Γ α where
  eval _ := f
  ok _ _ _ s _ := P s
  extra := 0
  code p t := Bank.copy (α := α) (.direct (2*t)) (.direct (2*i p))
  spec := by
    intro u a v s b p t m r ok room
    obtain ⟨lt, eq⟩ := valid r ok
    refine ⟨Bank.safe (by exact room) (by change 2*i p ≤ b; omega), ?_, ?_⟩
    · rw [Bank.run, slot, Addr.get, Addr.get, Bank.same]
      exact eq
    rw [Bank.run, Addr.get]
    exact Bank.frame _ _ _

/-- Named slots are disjoint from the scratch interval. -/
def scalar (α : Type) [Bank α] (i : ℕ) : Expr Γ α :=
  readAt (fun _ ↦ i) (fun a _ ↦ slot α a i) (i < ·) fun r h ↦
    ⟨h.trans_le r.le, r.base.choose_spec.keep α h⟩

/-- The current zero-based index. -/
def index (α : Type) [Bank α] : Expr (Γ.push α) ℕ :=
  readAt (fun p ↦ p.2.1) (fun _ v ↦ v.2.1) (fun _ ↦ True) fun r _ ↦
    ⟨r.locals.2.1, r.locals.2.2.2.1⟩

/-- The value before the current update. -/
def acc (α : Type) [Bank α] : Expr (Γ.push α) α :=
  readAt (fun p ↦ p.2.2) (fun _ v ↦ v.2.2) (fun _ ↦ True) fun r _ ↦
    ⟨r.locals.2.2.1, r.locals.2.2.2.2⟩

/-- Lift an outer expression through one binder without rebinding its variables. -/
def lift (x : Expr Γ α) (β : Type) [Bank β] : Expr (Γ.push β) α where
  eval u a v := x.eval u a v.1
  ok u a v := x.ok u a v.1
  extra := x.extra
  code p := x.code p.1
  spec r := x.spec ⟨r.le, r.base, r.locals.1⟩

/-- A natural instruction independent of scratch. -/
def atom (e : N) (f : Input → ℕ) (P : ℕ → Prop)
    (val : ∀ u m, e.eval u m = f u) (valid : ∀ u m b, P b → e.Valid u b m) :
    Expr Γ ℕ where
  eval u _ _ := f u
  ok _ _ _ _ b := P b
  extra := 0
  code _ t := .setN (.direct (2*t)) e
  spec := by
    intro u a v s b p t m _ ok room
    constructor
    · rw [Stmt.Safe]
      exact ⟨room, valid _ _ _ ok⟩
    · rw [Stmt.run, val]
      exact Function.update_self ..
    rw [Stmt.run]
    exact Frame.putN _ _ _

/-- Natural constants also give real constants by casting. -/
def lit (n : ℕ) : Expr Γ ℕ :=
  atom (.lit n) (fun _ ↦ n) (n ≤ ·) (by intros; rfl) (fun _ _ _ h ↦ h)

def k : Expr Γ ℕ := atom .size Input.k (fun _ ↦ True) (by intros; rfl) (by intros; trivial)
def m : Expr Γ ℕ := atom .copies Input.m (fun _ ↦ True) (by intros; rfl) (by intros; trivial)
def n : Expr Γ ℕ := atom .rows Input.n (fun _ ↦ True) (by intros; rfl) (by intros; trivial)

/-- Postprocess a natural in place. -/
def mapSlot (x : Expr Γ ℕ) (f : Input → ℕ → β) (P : Input → ℕ → ℕ → Prop)
    (c : ℕ → Stmt)
    (step : ∀ u b t a, 2*t ≤ b → P u (a.nat (2*t)) b →
      Result u b t (t+1) a (f u (a.nat (2*t))) (c t)) : Expr Γ β where
  eval u a v := f u (x.eval u a v)
  ok u a v s b := x.ok u a v s b ∧ P u (x.eval u a v) b
  extra := x.extra
  code p t := .seq (x.code p t) (c t)
  spec := by
    intro u a v s b p t z r ok room
    have h := x.spec r ok.1 room
    have eq : ((x.code p t).run u z).nat (2*t) = x.eval u a v := h.value
    have g := step u b t _ (by omega) (eq.symm ▸ ok.2 : P u
      (((x.code p t).run u z).nat (2*t)) b)
    constructor
    · rw [Stmt.Safe]
      exact ⟨h.safe, g.safe⟩
    · rw [Stmt.run, g.value, eq]
    rw [Stmt.run]
    exact h.frame.trans (g.frame.widen le_rfl (by omega))

/-- Natural-to-real conversion. -/
def cast (x : Expr Γ ℕ) : Expr Γ ℝ :=
  x.mapSlot (fun _ i ↦ i) (fun _ _ _ ↦ True)
    (fun t ↦ .setR (.direct (2*t)) (.cast (2*t))) (by
      intro u b t a h _
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putR _ _ _)

/-- Chronological request. -/
def request (x : Expr Γ ℕ) : Expr Γ ℕ :=
  x.mapSlot Input.request (fun u i b ↦ i ≤ b ∧ i < u.n)
    (fun t ↦ .setN (.direct (2*t)) (.request (2*t))) (by
      intro u b t a h g
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h, g⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putN _ _ _)

/-- Flat metric array. -/
def metric (x : Expr Γ ℕ) : Expr Γ ℝ :=
  x.mapSlot Input.metric (fun u i b ↦ i ≤ b ∧ i < u.m * u.m)
    (fun t ↦ .setR (.direct (2*t)) (.metric (2*t))) (by
      intro u b t a h g
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h, g⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putR _ _ _)

/-- Cache array. -/
def cache (x : Expr Γ ℕ) : Expr Γ ℝ :=
  x.mapSlot Input.cache (fun u i b ↦ i ≤ b ∧ i < (u.k+1)^29)
    (fun t ↦ .setR (.direct (2*t)) (.cache (2*t))) (by
      intro u b t a h g
      constructor
      · rw [Stmt.Safe]; exact ⟨h, h, g⟩
      · rw [Stmt.run]; exact Function.update_self ..
      rw [Stmt.run]; exact Frame.putR _ _ _)

/-- Evaluate two expressions, keeping both outputs live. -/
def pair (x : Expr Γ α) (y : Expr Γ β) (p : Γ.Loc) (t : ℕ) : Stmt :=
  .seq (x.code p t) (y.code p (t+1))

def space (x : Expr Γ α) (y : Expr Γ β) : ℕ := max x.extra (1+y.extra)

/-- The second computation preserves the first result, including when their
temporary regions overlap. -/
theorem pair_spec (x : Expr Γ α) (y : Expr Γ β) {u a v s b p t z d}
    (r : Ready (Γ := Γ) a v s p t z) (hx : x.ok u a v s b) (hy : y.ok u a v s b)
    (hd : x.space y ≤ d) (room : 2*(t+d) ≤ b) :
    let w := (x.pair y p t).run u z
    (x.pair y p t).Safe u b z ∧ Frame t (t+d+1) z w ∧
    slot α w t = x.eval u a v ∧ slot β w (t+1) = y.eval u a v := by
  unfold space at hd
  have h := x.spec r hx (by omega)
  have g := y.spec (r.next (t' := t+1) (by omega) h.frame) hy (by omega)
  simp only [pair, Stmt.run, Stmt.Safe]
  exact ⟨⟨h.safe, g.safe⟩, (h.frame.widen le_rfl (by omega)).trans
    (g.frame.widen (by omega) (by omega)), (g.frame.keep α (by omega)).trans h.value,
    g.value⟩

/-- Field operations with the nonzero check confined to division. -/
def bin (op : FieldOp) (x y : Expr Γ ℝ) : Expr Γ ℝ where
  eval u a v := op.eval (x.eval u a v) (y.eval u a v)
  ok u a v s b := x.ok u a v s b ∧ y.ok u a v s b ∧ (op = .div → y.eval u a v ≠ 0)
  extra := x.space y
  code p t := .seq (x.pair y p t) (.setR (.direct (2*t)) (.bin op (2*t) (2*(t+1))))
  spec := by
    intro u a v s b p t z r ok room
    obtain ⟨safe, frame, h, g⟩ := x.pair_spec y r ok.1 ok.2.1 le_rfl room
    have ht : 2*(t+1) ≤ b := by unfold space at room; omega
    constructor
    · rw [Stmt.Safe, Stmt.Safe]
      exact ⟨safe, (show 2*t ≤ b by omega), (show 2*t ≤ b by omega), ht,
        fun e hzero ↦ ok.2.2 e (g.symm.trans hzero)⟩
    · rw [Stmt.run, Stmt.run, R.eval, ← h, ← g]
      exact Function.update_self ..
    rw [Stmt.run, Stmt.run]
    exact frame.trans ((Frame.putR _ t _).widen le_rfl (by omega))

/-- Comparisons on either bank. -/
class Compare (α : Type) [Bank α] [LE α] where
  test : ℕ → ℕ → Guard
  valid : ∀ {i j b}, i ≤ b → j ≤ b → (test i j).Valid b
  holds : ∀ a i j, (test i j).holds a ↔ Bank.get (α := α) a i ≤ Bank.get a j

instance : Compare ℕ where
  test := Guard.natLE
  valid h g := ⟨h, g⟩
  holds _ _ _ := Iff.rfl

instance : Compare ℝ where
  test := Guard.realLE
  valid h g := ⟨h, g⟩
  holds _ _ _ := Iff.rfl

/-- Compile both branches but only execute and check the one selected. -/
def ifLE [LE α] [DecidableLE α] [Compare α] (x y : Expr Γ α)
    (yes no : Expr Γ β) : Expr Γ β where
  eval u a v := if x.eval u a v ≤ y.eval u a v then yes.eval u a v else no.eval u a v
  ok u a v s b := x.ok u a v s b ∧ y.ok u a v s b ∧
    (x.eval u a v ≤ y.eval u a v → yes.ok u a v s b) ∧
    (¬x.eval u a v ≤ y.eval u a v → no.ok u a v s b)
  extra := max (x.space y) (max yes.extra no.extra)
  code p t := .seq (x.pair y p t) (.branch (Compare.test α (2*t) (2*(t+1)))
    (yes.code p t) (no.code p t))
  spec := by
    intro u a v s b p t z r ok room
    obtain ⟨safe, frame, h, g⟩ := x.pair_spec y r ok.1 ok.2.1 (le_max_left ..) room
    have ht : 2*(t+1) ≤ b := by unfold space at room; omega
    have test : (Compare.test α (2*t) (2*(t+1))).holds ((x.pair y p t).run u z) ↔
        x.eval u a v ≤ y.eval u a v := by
      rw [Compare.holds, ← h, ← g]
      rfl
    have valid := Compare.valid (α := α) (show 2*t ≤ b by omega) ht
    have next := r.next le_rfl frame
    by_cases e : x.eval u a v ≤ y.eval u a v
    · have j := yes.spec next (ok.2.2.1 e) (by omega)
      constructor
      · rw [Stmt.Safe, Stmt.Safe]
        exact ⟨safe, valid, fun _ ↦ j.safe, fun hn ↦ (hn (test.mpr e)).elim⟩
      · rw [Stmt.run, Stmt.run, ite_eq_left (test.mpr e), ite_eq_left e, j.value]
      rw [Stmt.run, Stmt.run, ite_eq_left (test.mpr e)]
      exact frame.trans (j.frame.widen le_rfl (by omega))
    have j := no.spec next (ok.2.2.2 e) (by omega)
    constructor
    · rw [Stmt.Safe, Stmt.Safe]
      exact ⟨safe, valid, fun h' ↦ (e (test.mp h')).elim, fun _ ↦ j.safe⟩
    · rw [Stmt.run, Stmt.run, ite_eq_right (mt test.mp e), ite_eq_right e, j.value]
    rw [Stmt.run, Stmt.run, ite_eq_right (mt test.mp e)]
    exact frame.trans (j.frame.widen le_rfl (by omega))

/-- An indirect read at an already encoded odd address. -/
def readOdd (α : Type) [Bank α] (x : Expr Γ ℕ) : Expr Γ α where
  eval u a v := Bank.get a (x.eval u a v)
  ok u a v s b := x.ok u a v s b ∧ x.eval u a v ≤ b ∧ ∃ i, x.eval u a v = 2*i+1
  extra := x.extra
  code p t := .seq (x.code p t) (Bank.copy α (.direct (2*t)) (.indirect (2*t)))
  spec := by
    intro u a v s b p t z r ok room
    have h := x.spec r ok.1 room
    have eq : ((x.code p t).run u z).nat (2*t) = x.eval u a v := h.value
    obtain ⟨i, hi⟩ := ok.2.2
    obtain ⟨l, f⟩ := (r.next le_rfl h.frame).base
    obtain ⟨hn, hr⟩ := f (x.eval u a v) (by intros; omega)
    constructor
    · rw [Stmt.Safe]
      refine ⟨h.safe, Bank.safe ?_ ?_⟩
      · change 2*t ≤ b; omega
      exact ⟨by omega, eq.trans_le ok.2.1⟩
    · rw [Stmt.run, Bank.run, Addr.get, Addr.get, eq, slot, Bank.same]
      exact Bank.congr hn hr
    rw [Stmt.run, Bank.run, Addr.get]
    exact h.frame.trans ((Bank.frame _ t _).widen le_rfl (by omega))

end Expr

end OnlineMetricMatching.PathAllocation.LocalArrays
