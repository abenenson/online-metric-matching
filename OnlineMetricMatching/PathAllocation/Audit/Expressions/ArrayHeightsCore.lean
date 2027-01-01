module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExpr
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LogSeriesBits

/-!
# Polynomial heights of actual expression writes

`Tame` asks for a polynomial in the common height and address bound. It
controls the result and the entire executed sequence of real assignments,
including temporary writes. Initial scratch is unrestricted. The caller
accounts for real data entering through casts, metric and cache reads.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

namespace Heights

/-- Only assignments bringing in an external real value or a cast. -/
def sources (L : ℕ) : ScalarChecks where
  nat _ _ _ _ := True
  real u m _ e := match e with
    | .cast _ | .metric _ | .cache _ => Fits L (e.eval u m)
    | _ => True
  branch _ _ _ := True
  loop _ _ _ := True

/-- Every executed real assignment, with operands from its own pre-state. -/
def writes (L : ℕ) : ScalarChecks where
  nat _ _ _ _ := True
  real u m _ e := Fits L (e.eval u m)
  branch _ _ _ := True
  loop _ _ _ := True

/-- Only the original real table is bounded, independently of the scalar frontier s. -/
structure Original (L s : ℕ) (a : Mem) : Prop where
  table : ∀ i, Fits L (a.real (2*i+1))

end Heights

/-- Sequential checks use the actual intermediate memory. -/
theorem Heights.seq {c d : Stmt} {P : ScalarChecks} {u : Input} {m : Mem} :
    (c.seq d).checks P u m ↔ c.checks P u m ∧ d.checks P u (c.run u m) := by
  rw [Stmt.checks]

namespace Heights
variable {c : Stmt} {L K : ℕ} {u : Input} {m : Mem}

/-- Weaken any callback, without changing the set of executed instructions. -/
theorem weaken {P Q : ScalarChecks}
    (hn : ∀ a d e, P.nat u a d e → Q.nat u a d e)
    (hr : ∀ a d e, P.real u a d e → Q.real u a d e)
    (hg : ∀ a g, P.branch u a g → Q.branch u a g)
    (hl : ∀ a i, P.loop u a i → Q.loop u a i)
    (h : c.checks P u m) : c.checks Q u m := by
  induction c generalizing m with
  | setN d e => rw [Stmt.checks] at h ⊢; exact hn _ _ _ h
  | setR d e => rw [Stmt.checks] at h ⊢; exact hr _ _ _ h
  | seq _ _ ih jh =>
    rw [Stmt.checks] at h ⊢
    exact ⟨ih h.1, jh h.2⟩
  | branch _ _ _ ih jh =>
    rw [Stmt.checks] at h ⊢
    exact ⟨hg _ _ h.1, fun e ↦ ih (h.2.1 e), fun e ↦ jh (h.2.2 e)⟩
  | loop _ _ ih =>
    rw [Stmt.checks] at h ⊢
    exact ⟨hl _ _ h.1, fun j hj ↦ ih (h.2 j hj)⟩

theorem writes_mono (h : c.checks (writes L) u m) (le : L ≤ K) :
    c.checks (writes K) u m :=
  weaken (by intros; trivial) (fun _ _ _ f ↦ Fits.mono f le)
    (by intros; trivial) (by intros; trivial) h

theorem sources_mono (h : c.checks (sources L) u m) (le : L ≤ K) :
    c.checks (sources K) u m := by
  refine weaken (by intros; trivial) ?_ (by intros; trivial) (by intros; trivial) h
  intro a d e f
  cases e <;> first | exact Fits.mono f le | trivial

theorem Original.mono {s : ℕ} {a : Mem} (h : Original L s a) (le : L ≤ K) :
    Original K s a :=
  ⟨fun i ↦ (h.table i).mono le⟩

/-- Signed division does not require a new bit for the sign. -/
theorem div_ne_zero {x y : ℝ} (hx : Fits L x) (hy : Fits K y) (hne : y ≠ 0) :
    Fits (L+K) (x/y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← neg_div_neg_eq]
    exact hx.neg.div hy.neg (neg_pos.mpr h)
  exact hx.div hy h

/-- Common height bound for the four exact real arithmetic instructions. -/
theorem field {x y : ℝ} (op : FieldOp) (hx : Fits L x) (hy : Fits K y)
    (nz : op = .div → y ≠ 0) : Fits (L+K+1) (op.eval x y) := by
  cases op with
  | add => exact hx.add hy
  | sub => simpa only [FieldOp.eval, sub_eq_add_neg] using hx.add hy.neg
  | mul => exact (hx.mul hy).mono (Nat.le_succ _)
  | div => exact (div_ne_zero hx hy (nz rfl)).mono (Nat.le_succ _)

end Heights

/-- Heights concern reals. Natural values are checked at the point of casting. -/
class ValueHeight (α : Type) [Bank α] where
  fits : ℕ → α → Prop
  mono : ∀ {L K x}, fits L x → L ≤ K → fits K x
  table : ∀ {L s a i}, Heights.Original L s a → fits L (Bank.get a (2*i+1))
  copy : ∀ {L u m} {d e : Addr}, fits L (Bank.get m (e.get m)) →
    (Bank.copy α d e).checks (Heights.writes L) u m

instance : ValueHeight ℕ where
  fits _ _ := True
  mono _ _ := trivial
  table _ := trivial
  copy := by intros; change Stmt.checks _ _ (.setN _ _) _; rw [Stmt.checks]; trivial

instance : ValueHeight ℝ where
  fits := Fits
  mono := Fits.mono
  table h := h.table _
  copy := by
    intro L u m d e h
    change Stmt.checks _ _ (.setR d (.read e)) _
    rw [Stmt.checks]
    exact h

/-- Only the semantic values of the live binders need to be small. -/
class ScopeHeight (Γ : Scope) where
  fits : ℕ → Γ.Val → Prop
  mono : ∀ {L K v}, fits L v → L ≤ K → fits K v

instance : ScopeHeight Scope.empty where
  fits _ _ := True
  mono _ _ := trivial

variable {Γ : Scope} [ScopeHeight Γ] {α : Type} [Bank α] [ValueHeight α]

instance : ScopeHeight Γ.indexed where
  fits L v := ScopeHeight.fits (Γ := Γ) L v.1
  mono h le := ScopeHeight.mono (Γ := Γ) h le

instance : ScopeHeight (Γ.push α) where
  fits L v := ScopeHeight.fits (Γ := Γ) L v.1 ∧ ValueHeight.fits L v.2.2
  mono h le := ⟨ScopeHeight.mono (Γ := Γ) h.1 le, ValueHeight.mono h.2 le⟩

/-- Pointwise execution guarantee with a specified bound function. -/
def TameAt (x : Expr Γ α) (p : ℕ → ℕ) : Prop :=
  ∀ {L b u a v s loc t m}, 1 ≤ b → b ≤ L → Ready (Γ := Γ) a v s loc t m →
    x.ok u a v s b → 2*(t+x.extra) ≤ b →
    Heights.Original L s a → ScopeHeight.fits (Γ := Γ) L v →
    (x.code loc t).checks (Heights.sources L) u m →
    ValueHeight.fits (p L) (x.eval u a v) ∧ (x.code loc t).checks (Heights.writes (p L)) u m

/-- A fixed expression has one polynomial for all eligible states and all inputs. -/
def Tame (x : Expr Γ α) : Prop := ∃ p, Poly p ∧ TameAt x p

/-- Increase the output envelope pointwise. No monotonicity of p is required. -/
theorem TameAt.mono {x : Expr Γ α} {p q : ℕ → ℕ} (h : TameAt x p) (le : ∀ L, p L ≤ q L) :
    TameAt x q := by
  intro L b u a v s loc t m hb hL r ok room orig ctx src
  obtain ⟨val, w⟩ := h hb hL r ok room orig ctx src
  exact ⟨ValueHeight.mono val (le L), Heights.writes_mono w (le L)⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
