module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracle
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Integer parameters for probability updates

A single cap `U` controls the block count, total number of entries and inverse
tolerance. `settings` supplies the numerical input to `Smooth.oracle_valid`.
The grid, series length and gradient magnitude meet the oracle ceilings exactly.
The parameters and the denominators of both rates use only fixed polynomials,
so a polynomial cap gives polynomial bounds throughout.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.SolverSettings

open Smooth RunningTime.RAM

/-- The uniform modulus at an integer cap. -/
def mixModulus (U : ℕ) : ℕ :=
  let flow := 100 * U * ((2 * U + 2) * (2 * U) + 2 * (2 * U) ^ 2) + 3 * (2 * U)
  U ^ 2 * (2 * U ^ 2) * (1 + (4 + 400 * U + 3) + (flow + 4 * U))

/-- Denominator of the uniform mixing fraction. -/
def gammaDen (U : ℕ) : ℕ := (U * (1 + mixModulus U)) ^ 2

/-- Denominator of the signed gradient grid. -/
def D (U : ℕ) : ℕ := 8 * U ^ 2

/-- Radius for the logarithm estimates at the chosen mixing fraction. -/
def rad (U : ℕ) : ℕ := 2 * U * gammaDen U

/-- Number of terms in each logarithm approximation. -/
def n (U : ℕ) : ℕ := D U * (200 * U ^ 4 * rad U)

/-- Integral bound for the gradient, including one unit for approximation. -/
def mag (U : ℕ) : ℕ :=
  let mass := 100 * U * (rad U + 1 + rad U) + 6
  U ^ 2 * (U + (mass * U + 4 * U * U)) + 1

/-- Denominator of the multiplicative update rate. -/
def etaDen (U : ℕ) : ℕ := 2 * U ^ 2 * (mag U + 1) ^ 2

/-- Iteration count making rate times rounds exactly the square of the cap. -/
def T (U : ℕ) : ℕ := U ^ 2 * etaDen U

/-- Both reciprocal rates have positive denominators on the solver's domain. -/
theorem denominators_pos {U : ℕ} (hU : 2 ≤ U) : 0 < gammaDen U ∧ 0 < etaDen U := by
  have hu : 0 < U := by omega
  unfold gammaDen etaDen
  constructor <;> positivity

/-- The mixing threshold is itself a reciprocal integer. -/
theorem mixLimit_eq (U : ℕ) : mixLimit U = 1 / (gammaDen U : ℝ) := by
  unfold mixLimit modulus factor ChargeModulus.flowFactor gammaDen mixModulus
  rw [one_div_pow]
  push_cast
  rfl

/-- The radius is integral, even before forming the series threshold. -/
theorem radius_eq (U : ℕ) : radius U (mixLimit U) = rad U := by
  rw [radius, mixLimit_eq, div_div_eq_mul_div, div_one, rad]
  push_cast
  rfl

/-- Exact denominator for the gradient grid. -/
theorem denominator_eq (U : ℕ) : denominator U = D U := by
  unfold denominator
  rw [show 8 * (U : ℝ) ^ 2 = D U by unfold D; push_cast; rfl, Nat.ceil_natCast]

/-- Exact series threshold at the chosen grid spacing. -/
theorem terms_eq (U : ℕ) : terms U (mixLimit U) (D U) = n U := by
  have h : (n U : ℝ) = D U * (200 * (U : ℝ) ^ 4 * rad U) := by
    unfold n
    push_cast
    rfl
  rw [terms, radius_eq, ← h, Nat.ceil_natCast]

/-- The gradient bound plus one is already an integer. -/
theorem limit_eq (U : ℕ) : limit U (mixLimit U) = mag U := by
  have h : (mag U : ℝ) = gradientBound U (mixLimit U) + 1 := by
    unfold gradientBound atomBound massBound mag
    rw [radius_eq]
    push_cast
    rfl
  rw [limit, ← h, Nat.ceil_natCast]

/-- Exact cancellation of the learning rate against the iteration count. -/
theorem rate_rounds {U : ℕ} (hU : 2 ≤ U) :
    1 / (etaDen U : ℝ) * T U = (U : ℝ) ^ 2 := by
  have hd := (denominators_pos hU).2
  rw [T, Nat.cast_mul, Nat.cast_pow, mul_left_comm, one_div_mul_cancel (by positivity), mul_one]

variable {B S : Type} {I : B → Type} [Fintype B] [∀ b, Fintype (I b)]

/-- Numerical settings for every game with the indicated sizes and rates.
The argument is independent of the payoff expansion and the pure reply. -/
theorem settings {U : ℕ} {P : Updates.Game I S} (hU : 2 ≤ U)
    (hb : Fintype.card B ≤ U) (he : (∑ b, Fintype.card (I b)) ≤ U)
    (ht : 1 / (U : ℝ) ≤ P.τ) (hG : P.G = mag U) (hη : P.η = 1 / (etaDen U : ℝ)) :
    Settings P U (mixLimit U) (D U) (n U) (T U) := by
  have hu : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hp : 0 < (U : ℝ) := by linarith
  have hd := (denominators_pos hU).2
  obtain ⟨hpos, hone⟩ := mixLimit_range hu
  refine ⟨⟨hu, hpos, hone, (denominator_eq U).le, (terms_eq U).le⟩, ht,
    mix_budget hu ht le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [limit_eq, hG]
  · rw [hη]
    positivity
  · rw [hη, hG, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num), etaDen]
    push_cast
    have hs : (1 : ℝ) ≤ (U : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((mag U : ℝ) + 1)),
      Nat.cast_nonneg (α := ℝ) (mag U)]
  · have hc : (Fintype.card B : ℝ) ≤ U := by exact_mod_cast hb
    rw [hη, hG, etaDen]
    push_cast
    apply le_trans _ ht
    field_simp
    have hm := Nat.cast_nonneg (α := ℝ) (mag U)
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (mag U : ℝ)),
      mul_nonneg hp.le hm, mul_nonneg hp.le (sq_nonneg (mag U : ℝ))]
  · have : 0 < U := by omega
    unfold T
    positivity
  · rw [hη, rate_rounds hU]
    calc
      _ ≤ (U : ℝ) := by exact_mod_cast he
      _ = (U : ℝ) ^ 2 * (1 / U) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

variable {U : ℕ → ℕ}

/-- The modulus uses only polynomial operations on the cap. -/
theorem mixModulus_poly (hU : Poly U) : Poly (fun k ↦ mixModulus (U k)) := by
  unfold mixModulus
  repeat' first | exact hU | apply Poly.const | apply Poly.add | apply Poly.pow | apply Poly.mul

/-- Polynomial denominator for the mixing fraction. -/
theorem gammaDen_poly (hU : Poly U) : Poly (fun k ↦ gammaDen (U k)) :=
  (hU.mul ((Poly.const 1).add (mixModulus_poly hU))).pow 2

/-- Polynomial denominator for the signed grid. -/
theorem D_poly (hU : Poly U) : Poly (fun k ↦ D (U k)) :=
  (Poly.const 8).mul (hU.pow 2)

/-- Polynomial radius for the logarithm approximations. -/
theorem rad_poly (hU : Poly U) : Poly (fun k ↦ rad (U k)) :=
  ((Poly.const 2).mul hU).mul (gammaDen_poly hU)

/-- Polynomial number of logarithm terms. -/
theorem n_poly (hU : Poly U) : Poly (fun k ↦ n (U k)) :=
  (D_poly hU).mul (((Poly.const 200).mul (hU.pow 4)).mul (rad_poly hU))

/-- Polynomial magnitude on the gradient grid. -/
theorem mag_poly (hU : Poly U) : Poly (fun k ↦ mag (U k)) := by
  unfold mag
  repeat' first
    | exact hU
    | exact rad_poly hU
    | apply Poly.const
    | apply Poly.add
    | apply Poly.pow
    | apply Poly.mul

/-- Polynomial denominator for the update rate. -/
theorem etaDen_poly (hU : Poly U) : Poly (fun k ↦ etaDen (U k)) :=
  ((Poly.const 2).mul (hU.pow 2)).mul (((mag_poly hU).add (Poly.const 1)).pow 2)

/-- Polynomial total iterations. -/
theorem T_poly (hU : Poly U) : Poly (fun k ↦ T (U k)) :=
  (hU.pow 2).mul (etaDen_poly hU)

end OnlineMetricMatching.PathAllocation.SolverSettings
