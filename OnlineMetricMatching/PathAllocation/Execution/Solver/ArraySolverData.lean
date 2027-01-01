module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Solver.GameExpansion
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.OracleBits
public import OnlineMetricMatching.PathAllocation.Solver.SolverCaps

/-!
# Solver bounds from the stored sample game

`data` derives the atom estimates from the stored inventory and marks.
`positive` and `round_spec` hold at every round. The bound in `heights`
uses the prescribed horizon and includes its final normalized point.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySolverData

open LocalArrays SolverCaps SolverSettings Updates
open scoped Classical

/-- Learning rate used by the service. -/
def eta (k : ℕ) : ℝ := 1 / (etaDen (U k) : ℝ)

/-- Mixing fraction read from the fixed controls. -/
def gamma (k : ℕ) : ℝ := 1 / (gammaDen (U k) : ℝ)

/-- The solver's analytic mixing parameter is the reciprocal used in the arrays. -/
theorem gamma_eq (k : ℕ) : Smooth.mixLimit (U k) = gamma k := mixLimit_eq _

/-- The height bound remains polynomial at the sampled game's cap. -/
theorem bits_poly : RunningTime.RAM.Poly (fun k ↦ OracleBits.bits (U k)) :=
  OracleBits.bits_poly U_poly

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}

/-- The service oracle with the three sampled atom tables. -/
def oracle [ScanOrder X] {k : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
    (hS : G.S.Nonempty) : Oracle G.I ↥G.S ℝ :=
  G.solver hS (U k) (GameExpansion.c G) (GameExpansion.a G)

private theorem cap_power (k n : ℕ) : ((k : ℝ)+1)^(100*n) = (P k : ℝ)^n := by
  rw [P, Nat.cast_pow, Nat.cast_add_one, pow_mul]

variable {u : Input} {a : Mem} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (h : ArrayGameInput.Context u a s b e run G)

include h

theorem cap_large : 2 ≤ U u.k := (ArrayControls.cap_spec h.hk).1

theorem gamma_range : 0 < gamma u.k ∧ gamma u.k ≤ 1 := by
  rw [← gamma_eq]
  exact Smooth.mixLimit_range (by exact_mod_cast cap_large h)

private theorem rows_le : Fintype.card (Fin (t+1)) ≤ ∑ x, G.cap x := by
  rw [Fintype.card_fin]
  exact h.hcap

/-- Row feasibility supplies every block, including the count and branch blocks. -/
theorem nonempty : ∀ l, Nonempty (G.I l) :=
  GameProduct.nonempty G.cap G.H.cell _ _ (rows_le h)

/-- Uniform evaluation is on the product of simplexes. -/
theorem uniform_valid : IsPoint (Planes.uniform G.I) :=
  let := nonempty h
  Planes.uniform_valid

/-- Each single-coordinate probe is on the same product. -/
theorem probe_valid (l) (i : G.I l) : IsPoint (AffineTests.probe l i : Point G.I) :=
  let := nonempty h
  AffineTests.probe_valid l i

private theorem dimensions :
    Fintype.card (GameProduct.Block (Fin (t+1)) G.H.Vertex
      (SampleMenu.O (Fin (t+1)) (topLevel u.k) u.k)) ≤ U u.k ∧
    (∑ l, Fintype.card (G.I l)) ≤ U u.k := by
  have cast {d : ℕ} (hd : (d : ℝ) ≤ SampleRouteBounds.u u.k) : d ≤ P u.k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [P, Nat.cast_pow, Nat.cast_add_one]
    exact hd
  have small := h.total.le.trans h.small
  have hc := small.trans (pow_le_P _ (by decide))
  have hv := cast (SampleRouteBounds.card_vertex h.bounds G.D G.ω h.raw.sites_le)
  have ho := cast (SampleRouteBounds.card_offer h.bounds ((rows_le h).trans small))
  have hx := h.raw.sites_le.trans ((pow_one u.k).symm.le.trans (pow_le_P _ (by decide)))
  have hr := (rows_le h).trans hc
  exact ⟨blocks_le G h.bounds hv ho hr, SolverCaps.entries_le G h.bounds hv ho hx hr hc⟩

/-- Total number of active entries over all blocks. -/
theorem entries_le : (∑ l, Fintype.card (G.I l)) ≤ U u.k := (dimensions h).2

/-- The per-site tick limit suffices without a conservation hypothesis. -/
theorem inventory_le (x : X) : |G.z x| ≤ P u.k := by
  rw [h.inventory, Transport.fraction, abs_of_nonneg (by positivity)]
  exact (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (Nat.pow_pos h.hk))).trans
    (Nat.cast_le.mpr ((h.tick_le x).trans (pow_le_P _ (by decide))))

/-- The mark interval bounds the rounded charge at every destination. -/
theorem charge_le (r : Fin (t+1)) (x : X) : |G.charge r x| ≤ (P u.k : ℝ)^10 := by
  have hc := (ChargeGrid.charge_bounds G.D G.ω (SampleTree.depth u.k) h.hd h.raw.dist_le
    h.hk h.raw.sites_le (G.xs r) x (h.marks r).1 (h.marks r).2).2.2
  rw [h.charge, abs_of_nonneg hc.1, ← cap_power]
  exact hc.2.trans (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide))

/-- All actions have valid, capped atoms with nonnegative bounded weights.
Only the data projection of the expansion is needed. -/
theorem data (y : ↥G.S) :
    Smooth.Data (U u.k) (GameExpansion.c G y) (GameExpansion.a G y) := by
  let := nonempty h
  have hg := gamma_range h
  exact (GameExpansion.expansion G 0 (τ u.k) (eta u.k) (mag (U u.k)) (gamma u.k)
    h.bounds h.raw.sites_le (rows_le h) h.total.le h.small (dimensions h).1
    (h.B₁.trans (cap_power _ _)) (h.B₂.trans (cap_power _ _))
    (inventory_le h) (charge_le h) hg.1 hg.2).data y

variable [ScanOrder X] (hS : G.S.Nonempty)

local notation "𝒪" => (oracle G hS)
local notation "M" => (U u.k)
local notation "z" => OracleBits.gridInput G hS M (GameExpansion.c G) (GameExpansion.a G)

/-- Every raw weight stays strictly positive. -/
theorem positive (j : ℕ) : ∀ l i, 0 < (𝒪).weights (eta u.k) j l i :=
  let := nonempty h
  OracleBits.positive G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) j

/-- Normalizing the weights gives a probability vector in each block. -/
theorem point_valid (j : ℕ) : IsPoint ((𝒪).point (eta u.k) j) :=
  let := nonempty h
  OracleBits.point_valid G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) j

/-- The point used for comparisons and gradient evaluation is valid. -/
theorem mixed_valid (j : ℕ) : IsPoint (Planes.mix (gamma u.k) ((𝒪).point (eta u.k) j)) :=
  let := nonempty h
  Planes.mix_valid (gamma_range h).1.le (gamma_range h).2 (point_valid h hS j)

/-- The finite approximation lies in the signed grid's range. -/
theorem input_bound (j : ℕ) (l) (i : G.I l) : |z j l i| ≤ mag M :=
  let := nonempty h
  OracleBits.input_bound G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) j l i

/-- The actual gradient has the required index and one-sided rounding error. -/
theorem round_spec (j : ℕ) (l) (i : G.I l) :
    GridArithmetic.Rounded (mag M * D M) (D M) (z j l i)
      (Smooth.index (mag M) (D M) (z j l i)) ((𝒪).gradient (eta u.k) j l i) :=
  let := nonempty h
  OracleBits.round_spec G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) j l i

/-- Any successful grid evaluation returns the solver's index and gradient. -/
theorem round_eq (j : ℕ) (l) (i : G.I l) {r : ℕ} {q : ℝ}
    (hr : GridArithmetic.Rounded (mag M * D M) (D M) (z j l i) r q) :
    r = Smooth.index (mag M) (D M) (z j l i) ∧ q = (𝒪).gradient (eta u.k) j l i :=
  let := nonempty h
  OracleBits.round_eq G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) j l i hr

/-- Heights for the raw weights, update arithmetic, sums and both points. -/
theorem heights : OracleBits.Heights G hS M (GameExpansion.c G) (GameExpansion.a G) :=
  let := nonempty h
  OracleBits.heights G hS M (GameExpansion.c G) (GameExpansion.a G)
    (cap_large h) (data h) (entries_le h)

end OnlineMetricMatching.PathAllocation.ArraySolverData
