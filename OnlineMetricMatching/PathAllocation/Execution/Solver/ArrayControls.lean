module

public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayControlsSettings

/-!
# Common budget for fixed array controls

`budget_poly` bounds every count by one polynomial in the input size.
`valid` supplies both the numerical inequalities and expression safety in any
scope. A caller can enlarge the budget to accommodate array addresses and
scratch space independently.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayControls

open LocalArrays RunningTime.RAM

/-- Common base of the cap and penalty powers. -/
def base (k : ℕ) : ℕ := (k + 1) ^ 100

/-- Cap used as the argument of all eight solver settings. -/
def cap (k : ℕ) : ℕ := base k ^ 60

/-- One bound for the fixed literals, loop lengths and grid sizes. -/
def budget (k : ℕ) : ℕ :=
  400 + k + base k + cap k + base k ^ 14 + base k ^ 30 + k ^ 16 + k ^ 24 + k ^ 8 +
    SolverSettings.mixModulus (cap k) + SolverSettings.gammaDen (cap k) +
    SolverSettings.D (cap k) + SolverSettings.rad (cap k) + SolverSettings.n (cap k) +
    SolverSettings.mag (cap k) + SolverSettings.etaDen (cap k) + SolverSettings.T (cap k) +
    2 * SolverSettings.mag (cap k) * SolverSettings.D (cap k)

/-- Bounds on the values returned by the natural expressions. -/
structure Bounds (k b : ℕ) : Prop where
  literal_le : 400 ≤ b
  size_le : k ≤ b
  P_le : base k ≤ b
  U_le : cap k ≤ b
  B₁_le : base k ^ 14 ≤ b
  B₂_le : base k ^ 30 ≤ b
  τDen_le : k ^ 16 ≤ b
  G_le : k ^ 24 ≤ b
  M_le : k ^ 8 ≤ b
  mixModulus_le : SolverSettings.mixModulus (cap k) ≤ b
  gammaDen_le : SolverSettings.gammaDen (cap k) ≤ b
  D_le : SolverSettings.D (cap k) ≤ b
  rad_le : SolverSettings.rad (cap k) ≤ b
  n_le : SolverSettings.n (cap k) ≤ b
  mag_le : SolverSettings.mag (cap k) ≤ b
  etaDen_le : SolverSettings.etaDen (cap k) ≤ b
  T_le : SolverSettings.T (cap k) ≤ b
  span_le : 2 * SolverSettings.mag (cap k) * SolverSettings.D (cap k) ≤ b

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- Base from the size register. -/
def P : Expr Γ ℕ := (Expr.k + Expr.lit 1) ^ 100

/-- Common solver cap. -/
def U : Expr Γ ℕ := P ^ 60

/-- Penalty for disagreement between cell marginals. -/
def B₁ : Expr Γ ℕ := P ^ 14

/-- Penalty for route violations. -/
def B₂ : Expr Γ ℕ := P ^ 30

/-- Inverse tolerance. -/
def τDen : Expr Γ ℕ := Expr.k ^ 16

/-- Service grid denominator, independent of the solver's gradient bound. -/
def G : Expr Γ ℕ := Expr.k ^ 24

/-- Number of units per request. -/
def M : Expr Γ ℕ := Expr.k ^ 8

/-- Reciprocal in the real bank. -/
def reciprocal (x : Expr Γ ℕ) : Expr Γ ℝ := (Expr.lit 1).cast / x.cast

/-- Solver tolerance. -/
def τ : Expr Γ ℝ := reciprocal τDen

/-- Mixing fraction. -/
def γ : Expr Γ ℝ := reciprocal (gammaDen U)

/-- Update rate. -/
def η : Expr Γ ℝ := reciprocal (etaDen U)

/-- All preconditions for the fixed expressions, together with their count bounds. -/
structure Valid (u : Input) (a : Mem) (v : Γ.Val) (s b : ℕ) : Prop extends Bounds u.k b where
  P_ok : (P (Γ := Γ)).ok u a v s b
  U_ok : (U (Γ := Γ)).ok u a v s b
  B₁_ok : (B₁ (Γ := Γ)).ok u a v s b
  B₂_ok : (B₂ (Γ := Γ)).ok u a v s b
  τDen_ok : (τDen (Γ := Γ)).ok u a v s b
  G_ok : (G (Γ := Γ)).ok u a v s b
  M_ok : (M (Γ := Γ)).ok u a v s b
  mixModulus_ok : (mixModulus U).ok u a v s b
  gammaDen_ok : (gammaDen U).ok u a v s b
  D_ok : (D U).ok u a v s b
  rad_ok : (rad U).ok u a v s b
  n_ok : (n U).ok u a v s b
  mag_ok : (mag U).ok u a v s b
  etaDen_ok : (etaDen U).ok u a v s b
  T_ok : (T U).ok u a v s b
  span_ok : (span U).ok u a v s b
  τ_ok : (τ (Γ := Γ)).ok u a v s b
  γ_ok : (γ (Γ := Γ)).ok u a v s b
  η_ok : (η (Γ := Γ)).ok u a v s b

theorem base_poly : Poly base := (Poly.input.add (Poly.const 1)).pow 100

theorem cap_poly : Poly cap := base_poly.pow 60

/-- A single polynomial for all the counts, including the signed grid search. -/
theorem budget_poly : Poly budget := by
  have h := ((Poly.const 400).add Poly.input).add base_poly
  have h := ((h.add cap_poly).add (base_poly.pow 14)).add (base_poly.pow 30)
  have h := ((h.add (Poly.input.pow 16)).add (Poly.input.pow 24)).add (Poly.input.pow 8)
  have h := (h.add (SolverSettings.mixModulus_poly cap_poly)).add
    (SolverSettings.gammaDen_poly cap_poly)
  have h := (h.add (SolverSettings.D_poly cap_poly)).add (SolverSettings.rad_poly cap_poly)
  have h := (h.add (SolverSettings.n_poly cap_poly)).add (SolverSettings.mag_poly cap_poly)
  have h := (h.add (SolverSettings.etaDen_poly cap_poly)).add (SolverSettings.T_poly cap_poly)
  exact h.add (((Poly.const 2).mul (SolverSettings.mag_poly cap_poly)).mul
    (SolverSettings.D_poly cap_poly))

/-- The bounds remain available when other commands enlarge the budget. -/
theorem bounds {k : ℕ} (hb : budget k ≤ b) : Bounds k b := by
  have split {x y : ℕ} (h : x + y ≤ b) : x ≤ b ∧ y ≤ b :=
    ⟨(Nat.le_add_right ..).trans h, (Nat.le_add_left ..).trans h⟩
  unfold budget at hb
  repeat' obtain ⟨hb, part⟩ := split hb
  constructor <;> with_reducible assumption

theorem P_eval : (P (Γ := Γ)).eval u a v = base u.k := rfl

theorem U_eval : (U (Γ := Γ)).eval u a v = cap u.k := rfl

theorem B₁_eval : (B₁ (Γ := Γ)).eval u a v = base u.k ^ 14 := rfl

theorem B₂_eval : (B₂ (Γ := Γ)).eval u a v = base u.k ^ 30 := rfl

theorem τDen_eval : (τDen (Γ := Γ)).eval u a v = u.k ^ 16 := rfl

theorem G_eval : (G (Γ := Γ)).eval u a v = u.k ^ 24 := rfl

theorem M_eval : (M (Γ := Γ)).eval u a v = u.k ^ 8 := rfl

theorem reciprocal_eval (x : Expr Γ ℕ) :
    (reciprocal x).eval u a v = 1 / (x.eval u a v : ℝ) := by
  change (↑(1 : ℕ) : ℝ) / ↑(x.eval u a v) = _
  rw [Nat.cast_one]

theorem τ_eval : (τ (Γ := Γ)).eval u a v = 1 / (u.k : ℝ) ^ 16 := by
  rw [τ, reciprocal_eval, τDen_eval, Nat.cast_pow]

theorem γ_eval : (γ (Γ := Γ)).eval u a v = 1 / (SolverSettings.gammaDen (cap u.k) : ℝ) :=
  reciprocal_eval _

theorem η_eval : (η (Γ := Γ)).eval u a v = 1 / (SolverSettings.etaDen (cap u.k) : ℝ) :=
  reciprocal_eval _

/-- A positive denominator and a bounded literal one make division safe. -/
theorem reciprocal_ok {x : Expr Γ ℕ} (hx : Fits x u a v s b) (bound : x.eval u a v ≤ b) :
    (reciprocal x).ok u a v s b :=
  ⟨⟨hx.pos.trans_le bound, trivial⟩, ⟨hx.safe bound, trivial⟩,
    fun _ ↦ Nat.cast_ne_zero.mpr hx.pos.ne'⟩

/-- The chosen cap and tolerance satisfy the numerical input to the solver. -/
theorem cap_spec {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ cap k ∧ 1 / (cap k : ℝ) ≤ 1 / (k : ℝ) ^ 16 := by
  have h : base k ≤ cap k :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos k))
      (by decide : 1 ≤ 60))
  have lower : k + 1 ≤ base k :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 1 ≤ 100))
  refine ⟨(Nat.succ_le_succ hk).trans (lower.trans h), ?_⟩
  have ht : k ^ 16 ≤ base k := (Nat.pow_le_pow_left (Nat.le_succ k) 16).trans
    (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 16 ≤ 100))
  rw [← Nat.cast_pow]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.pow_pos hk))
    (Nat.cast_le.mpr (ht.trans h))

/-- Fixed controls in an arbitrary local scope. No condition on array contents is needed. -/
theorem valid (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) : Valid u a v s b := by
  have h := bounds hb
  have len : ∀ d : ℕ, d ≤ 400 → d ≤ b := fun _ hd ↦ hd.trans h.literal_le
  have two := len 2 (by decide)
  have size : Fits Expr.k u a v s b := ⟨hk, fun _ ↦ trivial⟩
  have p : Fits P u a v s b :=
    (size.add (Fits.lit (by decide))).pow (by decide) (len 100 (by decide))
  have c : Fits U u a v s b := p.pow (by decide) (len 60 (by decide))
  have tol : Fits τDen u a v s b := size.pow (by decide) (len 16 (by decide))
  have mix := gammaDen_fits c two
  have rate := etaDen_fits c two
  exact ⟨h, p.safe h.P_le, c.safe h.U_le,
    (p.pow (by decide) (len 14 (by decide))).safe h.B₁_le,
    (p.pow (by decide) (len 30 (by decide))).safe h.B₂_le, tol.safe h.τDen_le,
    (size.pow (by decide) (len 24 (by decide))).safe h.G_le,
    (size.pow (by decide) (len 8 (by decide))).safe h.M_le,
    (mixModulus_fits c two).safe h.mixModulus_le, mix.safe h.gammaDen_le,
    (D_fits c two).safe h.D_le, (rad_fits c two).safe h.rad_le,
    (n_fits c (len 4 (by decide))).safe h.n_le, (mag_fits c two).safe h.mag_le,
    rate.safe h.etaDen_le, (T_fits c two).safe h.T_le, (span_fits c two).safe h.span_le,
    reciprocal_ok tol h.τDen_le, reciprocal_ok mix h.gammaDen_le, reciprocal_ok rate h.etaDen_le⟩

/-- Uniform command budget in monomial form. Any larger address budget works too. -/
theorem command_budget :
    ∃ A d : ℕ, ∀ {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ},
      1 ≤ u.k → A * (u.k + 1) ^ d ≤ b → Valid u a v s b := by
  obtain ⟨A, d, h⟩ := budget_poly
  exact ⟨A, d, fun {_ u _ _ _ _} hk hb ↦ valid hk ((h u.k).trans hb)⟩

end OnlineMetricMatching.PathAllocation.ArrayControls
