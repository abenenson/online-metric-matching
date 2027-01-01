module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Solver.SolverCapsBounds
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Polynomial caps for the sampled game

`penalty₁` pays for lifting and deletion, and `penalty₂` pays for repairing
the product coordinates. Both depend only on k. The same `U` bounds both
penalties, the block count (`blocks_le`) and the entry count (`entries_le`).
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SolverCaps
open SampleParameters
open RunningTime.RAM (Poly)
open scoped Classical

/-- Common bound for the elementary sizes. -/
def P (k : ℕ) := (k + 1)^100

/-- Disagreement penalty per row. -/
def B₁ (k : ℕ) := P k ^ 14

/-- Constraint violation penalty. -/
def B₂ (k : ℕ) := P k ^ 30

/-- Common solver bound. -/
def U (k : ℕ) := P k ^ 60

/-- Error allowance for each comparison. -/
def τ (k : ℕ) : ℝ := 1 / (k : ℝ)^16

theorem P_poly : Poly P := (Poly.input.add (Poly.const 1)).pow 100
theorem B₁_poly : Poly B₁ := P_poly.pow 14
theorem B₂_poly : Poly B₂ := P_poly.pow 30
theorem U_poly : Poly U := P_poly.pow 60
theorem τ_inv_poly : Poly (fun k ↦ k^16) := Poly.input.pow 16

variable {k : ℕ}

theorem P_pos (k : ℕ) : 0 < P k := by unfold P; positivity
theorem B₁_pos (k : ℕ) : 0 < B₁ k := pow_pos (P_pos k) _
theorem B₂_pos (k : ℕ) : 0 < B₂ k := pow_pos (P_pos k) _
theorem U_pos (k : ℕ) : 0 < U k := pow_pos (P_pos k) _
theorem τ_pos (hk : 0 < k) : 0 < τ k := by unfold τ; positivity

theorem B₁_le_U (k : ℕ) : B₁ k ≤ U k := Nat.pow_le_pow_right (P_pos k) (by decide)
theorem B₂_le_U (k : ℕ) : B₂ k ≤ U k := Nat.pow_le_pow_right (P_pos k) (by decide)
theorem P_le_U (k : ℕ) : P k ≤ U k := le_self_pow₀ (P_pos k) (by decide)

theorem τ_inv (k : ℕ) : (τ k)⁻¹ = (↑(k^16 : ℕ) : ℝ) := by simp [τ]

/-- Convert smaller polynomial bounds on row, capacity or precision parameters. -/
theorem pow_le_P (k : ℕ) {n : ℕ} (hn : n ≤ 100) : k^n ≤ P k :=
  (Nat.pow_le_pow_left (Nat.le_succ k) n).trans (Nat.pow_le_pow_right (by omega) hn)

theorem τ_inv_le_P (k : ℕ) : (τ k)⁻¹ ≤ (P k : ℝ) := by
  rw [τ_inv]
  exact_mod_cast pow_le_P k (n := 16) (by decide)

private theorem thousand_le (hk : 0 < k) : 1000 ≤ (k + 1)^10 :=
  (by decide : 1000 ≤ 2^10).trans (Nat.pow_le_pow_left (by omega) _)

theorem P_large (hk : 0 < k) : 1000 ≤ P k :=
  (thousand_le hk).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem levels_le_P (hk : Bounds k) : 4 ^ topLevel k ≤ P k := by
  apply hk.scales.levels.trans
  calc
    _ ≤ (k + 1)^10 * (k + 1)^2 := Nat.mul_le_mul
      ((by decide : 8 ≤ 1000).trans (thousand_le hk.positive))
      (Nat.pow_le_pow_left (Nat.le_succ k) _)
    _ ≤ P k := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

/-- The height bound controls the reciprocal temperature in the deletion rate. -/
theorem beta_inv_le_P (hk : Bounds k) : (beta k)⁻¹ ≤ (P k : ℝ) := by
  have hl : SampleTree.L k ≤ (k + 1)^11 := by
    calc
      _ ≤ 2 ^ SampleTree.L k := Nat.lt_two_pow_self.le
      _ ≤ 4 * natK k := hk.scales.height
      _ ≤ 1000 * (k + 1) := by have := hk.growth.integer; omega
      _ ≤ (k + 1)^11 := by
        rw [show 11 = 10 + 1 by decide, pow_succ]
        exact Nat.mul_le_mul_right _ (thousand_le hk.positive)
  rw [beta, one_div, inv_inv]
  have h := Nat.pow_le_pow_left hl 5
  rw [← pow_mul] at h
  exact_mod_cast h.trans (show (k + 1)^(11 * 5) ≤ P k from
    Nat.pow_le_pow_right (by omega) (by decide))

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
    (G : SampleGame.Data X R (topLevel k) k) (hk : Bounds k)

local notation "V" => G.H.Vertex
local notation "O" => SampleMenu.O R (topLevel k) k

variable (hV : Fintype.card G.H.Vertex ≤ P k)
    (hO : Fintype.card (SampleMenu.O R (topLevel k) k) ≤ P k)
    (hX : Fintype.card X ≤ P k) (hR : Fintype.card R ≤ P k)

include hk hV hO

/-- The two coefficients of disagreement in the sampled deletion comparison. -/
theorem penalty₁ :
    SeparateLaws.liftFactor V O (64/3 * (k : ℝ)^2) +
      (ChargeModulus.rate (beta k) *
        (∑ e : Fin (topLevel k+1) × V, (4 : ℝ)^e.1.val))^2 / τ k ≤ (B₁ k : ℝ) := by
  rw [B₁, Nat.cast_pow]
  exact deletion_le (by exact_mod_cast P_large hk.positive) (by exact_mod_cast hV)
    (by exact_mod_cast hO) (by exact_mod_cast levels_le_P hk)
    (by exact_mod_cast pow_le_P k (n := 2) (by decide)) hk.row.beta hk.row.small
    (beta_inv_le_P hk) (τ_inv_le_P k)

include hR

/-- Number of probability vectors in the sampled game. -/
theorem blocks_le : Fintype.card (GameProduct.Block R V O) ≤ U k :=
  product_blocks_le (P_large hk.positive) hV hO hR

include hX

/-- Repair changes the row discrepancy by at most three times the violation. -/
theorem penalty₂ :
    3 * (Fintype.card R : ℝ) * B₁ k +
      (FlowCoordinates.factor V O (V ⊕ X) (P k))^2 / τ k ≤ (B₂ k : ℝ) := by
  rw [B₁, B₂, Nat.cast_pow, Nat.cast_pow]
  exact repair_le (by exact_mod_cast P_large hk.positive) (by exact_mod_cast hV)
    (by exact_mod_cast hO) (by exact_mod_cast hX) (by exact_mod_cast hR) (τ_inv_le_P k)

/-- Total number of coordinates in the sampled game. -/
theorem entries_le (hc : ∑ x, G.cap x ≤ P k) :
    ∑ b, Fintype.card (G.I b) ≤ U k :=
  product_entries_le G.cap G.H.cell (P_large hk.positive) hV hO hX hR hc

end OnlineMetricMatching.PathAllocation.SolverCaps
