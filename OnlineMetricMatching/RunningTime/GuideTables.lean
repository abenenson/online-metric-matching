module

public import OnlineMetricMatching.RunningTime.GuideTables.Time

/-!
# Computing one guide's tables

Call `guideTables` with a one-based guide number in natural register 230.
The geometry is indexed by site rank, the outputs by local copy. The
postcondition of `guideTables_spec` gives the exact prices, slopes, stop
coefficients and geometry pointers. The time bound uses only k and the
common polynomial stride.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

/-- Compute the three tables used by the pricing and distance commands. -/
def guideTables := Tables.populate

def guideTablesTime (k step : ℕ) := Tables.time (Tables.limit k step)

/-- The interpreter succeeds on every tape that supplies the cached coordinates. -/
theorem guideTables_spec {X : Type} [MetricSpace X] [Fintype X] {k T b : ℕ}
    {g : Tables.Guide k X} {v : Fin b → X} (p₀ : Ports k T) (s : State)
    (h : Tables.Inputs g v s) :
    Exec p₀ guideTables s (guideTablesTime k g.step) (Tables.Outputs g v s) :=
  Tables.populate_ok p₀ h

theorem guideTables_poly {step : ℕ → ℕ} (h : Poly step) :
    Poly (fun k ↦ guideTablesTime k (step k)) := by
  apply Tables.time_poly
  have hd : Poly Layout.stride := (Poly.const 256).mul (Poly.input.add (Poly.const 1))
  exact ((Poly.const 256).add ((Poly.const 250).mul h)).add ((Poly.const 4).mul (hd.pow 3))

end OnlineMetricMatching.RunningTime.RAM
