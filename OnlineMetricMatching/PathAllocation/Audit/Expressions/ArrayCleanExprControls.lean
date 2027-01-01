module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayControls

/-!
# Expression certificates for solver settings

Each setting preserves `Clean` for arbitrary inputs. Applying these rules to
`controls_U` gives the certificates at the common cap in any scope.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayControls

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {x : Expr Γ ℕ}

/-- The modulus depends only on the arithmetic certificate for its argument. -/
theorem controls_mixModulus (hx : Clean s x) : Clean s (mixModulus x) := by
  have twice := (lit 2).mul hx
  have flow := (((lit 100).mul hx).mul (((twice.add (lit 2)).mul twice).add
    ((lit 2).mul (twice.pow 2)))).add ((lit 3).mul twice)
  have coeff := ((lit 4).add ((lit 400).mul hx)).add (lit 3)
  exact ((hx.pow 2).mul ((lit 2).mul (hx.pow 2))).mul
    (((lit 1).add coeff).add (flow.add ((lit 4).mul hx)))

theorem controls_gammaDen (hx : Clean s x) : Clean s (gammaDen x) :=
  (hx.mul ((lit 1).add hx.controls_mixModulus)).pow 2

theorem controls_D (hx : Clean s x) : Clean s (D x) := (lit 8).mul (hx.pow 2)

theorem controls_rad (hx : Clean s x) : Clean s (rad x) :=
  ((lit 2).mul hx).mul hx.controls_gammaDen

theorem controls_n (hx : Clean s x) : Clean s (ArrayControls.n x) :=
  hx.controls_D.mul (((lit 200).mul (hx.pow 4)).mul hx.controls_rad)

theorem controls_mag (hx : Clean s x) : Clean s (mag x) := by
  have mass := (((lit 100).mul hx).mul
    ((hx.controls_rad.add (lit 1)).add hx.controls_rad)).add (lit 6)
  exact ((hx.pow 2).mul (hx.add ((mass.mul hx).add (((lit 4).mul hx).mul hx)))).add (lit 1)

theorem controls_etaDen (hx : Clean s x) : Clean s (etaDen x) :=
  ((lit 2).mul (hx.pow 2)).mul ((hx.controls_mag.add (lit 1)).pow 2)

theorem controls_T (hx : Clean s x) : Clean s (T x) :=
  (hx.pow 2).mul hx.controls_etaDen

theorem controls_span (hx : Clean s x) : Clean s (span x) :=
  ((lit 2).mul hx.controls_mag).mul hx.controls_D

theorem controls_reciprocal (hx : Clean s x) : Clean s (reciprocal x) :=
  (lit 1).cast.div hx.cast

/-- The fixed control expressions require no named scalar slots. -/
theorem controls_P : Clean s (P (Γ := Γ)) := (k.add (lit 1)).pow 100

theorem controls_U : Clean s (U (Γ := Γ)) := controls_P.pow 60

theorem controls_B₁ : Clean s (B₁ (Γ := Γ)) := controls_P.pow 14

theorem controls_B₂ : Clean s (B₂ (Γ := Γ)) := controls_P.pow 30

theorem controls_τDen : Clean s (τDen (Γ := Γ)) := k.pow 16

theorem controls_G : Clean s (G (Γ := Γ)) := k.pow 24

theorem controls_M : Clean s (M (Γ := Γ)) := k.pow 8

theorem controls_τ : Clean s (τ (Γ := Γ)) := controls_τDen.controls_reciprocal

theorem controls_γ : Clean s (γ (Γ := Γ)) := controls_U.controls_gammaDen.controls_reciprocal

theorem controls_η : Clean s (η (Γ := Γ)) := controls_U.controls_etaDen.controls_reciprocal

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
