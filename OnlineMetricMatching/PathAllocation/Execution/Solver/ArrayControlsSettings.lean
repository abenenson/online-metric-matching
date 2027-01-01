module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprArithmetic
public import OnlineMetricMatching.PathAllocation.Solver.SolverSettings

/-!
# Array expressions for the integer solver settings

Each expression takes the same arbitrary cap expression. On positive inputs the
output of a sum, product or positive power bounds each operand and all partial
powers. Thus even nested loops need only the returned value and a fixed bound
on literals. `ArrayControls` specializes these formulas to the machine size.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayControls

open LocalArrays Expr

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- A positive count whose own value suffices for its internal loops. -/
structure Fits (x : Expr Γ ℕ) (u : Input) (a : Mem) (v : Γ.Val) (s b : ℕ) : Prop where
  pos : 0 < x.eval u a v
  safe : x.eval u a v ≤ b → x.ok u a v s b

variable {x y : Expr Γ ℕ}

/-- Integer modulus for the mixing error. -/
def mixModulus (x : Expr Γ ℕ) : Expr Γ ℕ :=
  let flow := lit 100 * x * ((lit 2 * x + lit 2) * (lit 2 * x) +
    lit 2 * (lit 2 * x) ^ 2) + lit 3 * (lit 2 * x)
  x ^ 2 * (lit 2 * x ^ 2) * (lit 1 + (lit 4 + lit 400 * x + lit 3) + (flow + lit 4 * x))

/-- Denominator of the mixing fraction. -/
def gammaDen (x : Expr Γ ℕ) : Expr Γ ℕ := (x * (lit 1 + mixModulus x)) ^ 2

/-- Gradient grid denominator. -/
def D (x : Expr Γ ℕ) : Expr Γ ℕ := lit 8 * x ^ 2

/-- Logarithm radius. -/
def rad (x : Expr Γ ℕ) : Expr Γ ℕ := lit 2 * x * gammaDen x

/-- Logarithm series length. -/
def n (x : Expr Γ ℕ) : Expr Γ ℕ := D x * (lit 200 * x ^ 4 * rad x)

/-- Integral gradient bound. -/
def mag (x : Expr Γ ℕ) : Expr Γ ℕ :=
  let mass := lit 100 * x * (rad x + lit 1 + rad x) + lit 6
  x ^ 2 * (x + (mass * x + lit 4 * x * x)) + lit 1

/-- Denominator of the update rate. -/
def etaDen (x : Expr Γ ℕ) : Expr Γ ℕ := lit 2 * x ^ 2 * (mag x + lit 1) ^ 2

/-- Number of solver rounds. -/
def T (x : Expr Γ ℕ) : Expr Γ ℕ := x ^ 2 * etaDen x

/-- Width of the signed search interval on the gradient grid. -/
def span (x : Expr Γ ℕ) : Expr Γ ℕ := lit 2 * mag x * D x

theorem mixModulus_eval : (mixModulus x).eval u a v =
    SolverSettings.mixModulus (x.eval u a v) := rfl

theorem gammaDen_eval : (gammaDen x).eval u a v =
    SolverSettings.gammaDen (x.eval u a v) := rfl

theorem D_eval : (D x).eval u a v =
    SolverSettings.D (x.eval u a v) := rfl

theorem rad_eval : (rad x).eval u a v =
    SolverSettings.rad (x.eval u a v) := rfl

theorem n_eval : (n x).eval u a v =
    SolverSettings.n (x.eval u a v) := rfl

theorem mag_eval : (mag x).eval u a v =
    SolverSettings.mag (x.eval u a v) := rfl

theorem etaDen_eval : (etaDen x).eval u a v =
    SolverSettings.etaDen (x.eval u a v) := rfl

theorem T_eval : (T x).eval u a v =
    SolverSettings.T (x.eval u a v) := rfl

theorem span_eval : (span x).eval u a v =
    2 * SolverSettings.mag (x.eval u a v) * SolverSettings.D (x.eval u a v) := rfl

theorem Fits.lit {d : ℕ} (hd : 0 < d) : Fits (Expr.lit d) u a v s b :=
  ⟨hd, fun h ↦ h⟩

theorem Fits.add (hx : Fits x u a v s b) (hy : Fits y u a v s b) :
    Fits (x + y) u a v s b := by
  refine ⟨Nat.add_pos_left hx.pos _, ?_⟩
  intro h
  have l := (Nat.le_add_right _ _).trans h
  have r := (Nat.le_add_left _ _).trans h
  exact ⟨hx.safe l, hy.safe r, r⟩

theorem Fits.mul (hx : Fits x u a v s b) (hy : Fits y u a v s b) :
    Fits (x * y) u a v s b := by
  refine ⟨Nat.mul_pos hx.pos hy.pos, ?_⟩
  intro h
  have l := (Nat.le_mul_of_pos_right _ hy.pos).trans h
  have r := (Nat.le_mul_of_pos_left _ hx.pos).trans h
  exact ⟨hx.safe l, hy.safe r, l, r⟩

theorem Fits.pow {d : ℕ} (hx : Fits x u a v s b) (hd : 1 ≤ d) (len : d ≤ b) :
    Fits (x ^ d) u a v s b := by
  refine ⟨Nat.pow_pos hx.pos, ?_⟩
  intro h
  have l : x.eval u a v ≤ b :=
    (pow_one _).symm.le.trans ((Nat.pow_le_pow_right hx.pos hd).trans h)
  exact ⟨hd.trans len, hx.safe l, len, len, l, fun _ hj ↦
    (Nat.pow_le_pow_right hx.pos hj.le).trans h⟩

theorem mixModulus_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (mixModulus x) u a v s b := by
  unfold mixModulus
  repeat' first
    | exact hx
    | apply Fits.add
    | apply Fits.mul
    | exact Fits.lit (by decide)
    | refine Fits.pow ?_ (by decide : 1 ≤ 2) hb

theorem gammaDen_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (gammaDen x) u a v s b :=
  (hx.mul ((Fits.lit (by decide)).add (mixModulus_fits hx hb))).pow (by decide) hb

theorem D_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (D x) u a v s b :=
  (Fits.lit (by decide)).mul (hx.pow (by decide) hb)

theorem rad_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (rad x) u a v s b :=
  ((Fits.lit (by decide)).mul hx).mul (gammaDen_fits hx hb)

theorem n_fits (hx : Fits x u a v s b) (hb : 4 ≤ b) :
    Fits (n x) u a v s b := by
  have h : 2 ≤ b := le_trans (by decide : 2 ≤ 4) hb
  exact (D_fits hx h).mul
    (((Fits.lit (by decide)).mul (hx.pow (by decide) hb)).mul (rad_fits hx h))

theorem mag_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (mag x) u a v s b := by
  unfold mag
  repeat' first
    | exact hx
    | exact rad_fits hx hb
    | apply Fits.add
    | apply Fits.mul
    | exact Fits.lit (by decide)
    | refine Fits.pow ?_ (by decide : 1 ≤ 2) hb

theorem etaDen_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (etaDen x) u a v s b :=
  ((Fits.lit (by decide)).mul (hx.pow (by decide) hb)).mul
    (((mag_fits hx hb).add (Fits.lit (by decide))).pow (by decide) hb)

theorem T_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (T x) u a v s b :=
  (hx.pow (by decide) hb).mul (etaDen_fits hx hb)

theorem span_fits (hx : Fits x u a v s b) (hb : 2 ≤ b) :
    Fits (span x) u a v s b :=
  ((Fits.lit (by decide)).mul (mag_fits hx hb)).mul (D_fits hx hb)

theorem mixModulus_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.mixModulus (x.eval u a v) ≤ b) :
    (mixModulus x).ok u a v s b :=
  (mixModulus_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem gammaDen_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.gammaDen (x.eval u a v) ≤ b) :
    (gammaDen x).ok u a v s b :=
  (gammaDen_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem D_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.D (x.eval u a v) ≤ b) :
    (D x).ok u a v s b :=
  (D_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem rad_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.rad (x.eval u a v) ≤ b) :
    (rad x).ok u a v s b :=
  (rad_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem n_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 4 ≤ b)
    (bound : SolverSettings.n (x.eval u a v) ≤ b) :
    (n x).ok u a v s b :=
  (n_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem mag_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.mag (x.eval u a v) ≤ b) :
    (mag x).ok u a v s b :=
  (mag_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem etaDen_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.etaDen (x.eval u a v) ≤ b) :
    (etaDen x).ok u a v s b :=
  (etaDen_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem T_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : SolverSettings.T (x.eval u a v) ≤ b) :
    (T x).ok u a v s b :=
  (T_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

theorem span_ok (hx : x.ok u a v s b) (hp : 0 < x.eval u a v) (hb : 2 ≤ b)
    (bound : 2 * SolverSettings.mag (x.eval u a v) * SolverSettings.D (x.eval u a v) ≤ b) :
    (span x).ok u a v s b :=
  (span_fits ⟨hp, fun _ ↦ hx⟩ hb).safe bound

end OnlineMetricMatching.PathAllocation.ArrayControls
