module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysLanguage

/-!
# Scalar expressions with typed loop variables

Slots are numbered in pairs. Slot i uses address 2*i for a scalar in either bank.
Address 2*i+1 is the i-th entry of a table. The caller keeps slots below s and
provides a contiguous interval of even addresses for temporary results.
`Expr.spec` proves both execution safety and a frame rule for every placement.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- Changes confined to even slots in the half-open interval [l,h). -/
def Frame (l h : ℕ) (a m : Mem) : Prop :=
  ∀ i, (∀ j, l ≤ j → j < h → i ≠ 2*j) → m.nat i = a.nat i ∧ m.real i = a.real i

namespace Frame
variable {l h l' h' : ℕ} {a m z : Mem}

theorem refl (l h : ℕ) (a : Mem) : Frame l h a a := fun _ _ ↦ ⟨rfl, rfl⟩

theorem widen (f : Frame l h a m) (lo : l' ≤ l) (hi : h ≤ h') : Frame l' h' a m :=
  fun i hi' ↦ f i fun j hj hj' ↦ hi' j (lo.trans hj) (hj'.trans_le hi)

theorem trans (f : Frame l h a m) (g : Frame l h m z) : Frame l h a z :=
  fun i hi ↦ ⟨(g i hi).1.trans (f i hi).1, (g i hi).2.trans (f i hi).2⟩

theorem putN (a : Mem) (t x : ℕ) : Frame t (t+1) a (a.putN (2*t) x) := by
  intro i hi
  have h := hi t le_rfl (by omega)
  exact ⟨Function.update_of_ne h _ _, rfl⟩

theorem putR (a : Mem) (t : ℕ) (x : ℝ) : Frame t (t+1) a (a.putR (2*t) x) := by
  intro i hi
  have h := hi t le_rfl (by omega)
  exact ⟨rfl, Function.update_of_ne h _ _⟩

end Frame

/-- Common operations of the two storage banks. -/
class Bank (α : Type) where
  get : Mem → ℕ → α
  put : Mem → ℕ → α → Mem
  copy : Addr → Addr → Stmt
  same : ∀ m i x, get (put m i x) i = x
  congr : ∀ {a m : Mem} {i}, m.nat i = a.nat i → m.real i = a.real i → get m i = get a i
  frame : ∀ m t x, Frame t (t+1) m (put m (2*t) x)
  safe : ∀ {d e : Addr} {u b m}, d.Valid b m → e.Valid b m → (copy d e).Safe u b m
  run : ∀ d e u m, (copy d e).run u m = put m (d.get m) (get m (e.get m))

instance : Bank ℕ where
  get := Mem.nat
  put := Mem.putN
  copy d e := .setN d (.read e)
  same _ _ _ := Function.update_self ..
  congr h _ := h
  frame := Frame.putN
  safe hd he := by rw [Stmt.Safe]; exact ⟨hd, he⟩
  run _ _ _ _ := by rw [Stmt.run]; rfl

instance : Bank ℝ where
  get := Mem.real
  put := Mem.putR
  copy d e := .setR d (.read e)
  same _ _ _ := Function.update_self ..
  congr _ h := h
  frame := Frame.putR
  safe hd he := by rw [Stmt.Safe]; exact ⟨hd, he⟩
  run _ _ _ _ := by rw [Stmt.run]; rfl

variable {α : Type} [Bank α]

/-- Read the scalar at slot i. -/
def slot (α : Type) [Bank α] (m : Mem) (i : ℕ) : α := Bank.get m (2*i)

theorem Frame.keep {l h : ℕ} {a m : Mem} (f : Frame l h a m) (α : Type) [Bank α]
    {i : ℕ} (hi : i < l) : slot α m i = slot α a i := by
  obtain ⟨n, r⟩ := f (2*i) (by intros; omega)
  exact Bank.congr n r

/-- A scope supplies semantic values and their compile-time locations.
Its representation is stable under allocation above the current frontier. -/
structure Scope where
  Val : Type
  Loc : Type
  rep : Loc → Val → ℕ → Mem → Prop
  weaken : ∀ {p v t m t' z h}, rep p v t m → t ≤ t' → Frame t h m z → rep p v t' z

/-- Scope at the top level. -/
def Scope.empty : Scope := ⟨Unit, Unit, fun _ _ _ _ ↦ True, fun _ _ _ ↦ trivial⟩

/-- Extend a scope by a loop index and an accumulator of type α. -/
def Scope.push (Γ : Scope) (α : Type) [Bank α] : Scope where
  Val := Γ.Val × ℕ × α
  Loc := Γ.Loc × ℕ × ℕ
  rep p v t m := Γ.rep p.1 v.1 t m ∧ p.2.1 < t ∧ p.2.2 < t ∧
    slot ℕ m p.2.1 = v.2.1 ∧ slot α m p.2.2 = v.2.2
  weaken := by
    rintro p v t m t' z h ⟨r, i, j, x, y⟩ ht f
    exact ⟨Γ.weaken r ht f, i.trans_le ht, j.trans_le ht,
      (f.keep ℕ i).trans x, (f.keep α j).trans y⟩

/-- Conditions for evaluating relative to the original memory a, with the
first s slots reserved. Earlier computations may already have used scratch. -/
structure Ready {Γ : Scope} (a : Mem) (v : Γ.Val) (s : ℕ) (p : Γ.Loc) (t : ℕ)
    (m : Mem) : Prop where
  le : s ≤ t
  base : ∃ h, Frame s h a m
  locals : Γ.rep p v t m

/-- A fresh interval may be allocated even if a previous one extended past it. -/
theorem Ready.next {Γ : Scope} {a m z : Mem} {v : Γ.Val} {s t t' h : ℕ} {p : Γ.Loc}
    (r : Ready (Γ := Γ) a v s p t m) (ht : t ≤ t') (f : Frame t h m z) :
    Ready (Γ := Γ) a v s p t' z := by
  obtain ⟨l, g⟩ := r.base
  exact ⟨r.le.trans ht, ⟨max l h, (g.widen le_rfl (le_max_left ..)).trans
    (f.widen r.le (le_max_right ..))⟩, Γ.weaken r.locals ht f⟩

/-- Result of a compiled expression. The high endpoint is exclusive. -/
structure Result (u : Input) (b t h : ℕ) (m : Mem) (x : α) (c : Stmt) : Prop where
  safe : c.Safe u b m
  value : slot α (c.run u m) t = x
  frame : Frame t h m (c.run u m)

/-- A uniform program paired with its meaning, pointwise precondition and
static scratch size. The output occupies the first of 1 + extra slots. -/
structure Expr (Γ : Scope) (α : Type) [Bank α] where
  eval : Input → Mem → Γ.Val → α
  ok : Input → Mem → Γ.Val → ℕ → ℕ → Prop
  extra : ℕ
  code : Γ.Loc → ℕ → Stmt
  spec : ∀ {u a v s b p t m}, Ready (Γ := Γ) a v s p t m → ok u a v s b →
    2*(t+extra) ≤ b → Result u b t (t+extra+1) m (eval u a v) (code p t)

end OnlineMetricMatching.PathAllocation.LocalArrays
