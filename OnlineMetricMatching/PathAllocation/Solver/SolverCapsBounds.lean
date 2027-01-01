module

public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulus
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.FlowCoordinatesRepair
public import OnlineMetricMatching.PathAllocation.Solver.GameProductSize
public import OnlineMetricMatching.PathAllocation.Lift.SeparateLawsLift
import Mathlib.Tactic.GCongr

/-!
# Uniform bounds for the penalties and product dimensions

Work at an arbitrary common bound `p ≥ 1000`. In `deletion_le` the padded slots
contribute at most three powers of p. In `repair_le` the route modulus and
the size of the step type enter separately. Neither estimate uses the game payoff.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SolverCaps
open Finset
open scoped Classical

variable {V O X R : Type} [Fintype V] [Fintype O] [Fintype X] [Fintype R]

section Penalties
variable {p β t : ℝ}

private lemma absorb {x y : ℝ} {n : ℕ} (hp : 1000 ≤ p)
    (hx : x ≤ p ^ n) (hy : y ≤ p ^ n) : x + y ≤ p ^ (n + 1) := by
  rw [pow_succ]
  have hp' : 0 ≤ p := by linarith
  exact (add_le_add hx hy).trans (by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma rate_le (hp : 1000 ≤ p) (hb : β ≤ 1) (hi : β⁻¹ ≤ p) :
    ChargeModulus.rate β ≤ p ^ 2 := by
  rw [ChargeModulus.rate, div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ p by linarith)]

private lemma slots_le {n : ℕ} (hp : 1000 ≤ p) (hV : (Fintype.card V : ℝ) ≤ p)
    (hl : (4 : ℝ) ^ n ≤ p) :
    ∑ e : Fin (n+1) × V, (4 : ℝ) ^ e.1.val ≤ p ^ 3 := by
  have hn : (↑(n+1 : ℕ) : ℝ) ≤ p := by
    apply le_trans _ hl
    exact_mod_cast (show n + 1 ≤ 4 ^ n from Nat.lt_pow_self (by decide))
  have hp' : 0 ≤ p := by linarith
  calc
    _ ≤ ∑ _ : Fin (n+1) × V, p := sum_le_sum fun e _ ↦
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_of_lt_succ e.1.isLt)).trans hl
    _ ≤ p * p * p := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul]
      gcongr
    _ = _ := by ring

/-- The linear lift loss and the squared coefficient of the deletion loss. -/
theorem deletion_le {n : ℕ} {q : ℝ} (hp : 1000 ≤ p) (hV : (Fintype.card V : ℝ) ≤ p)
    (hO : (Fintype.card O : ℝ) ≤ p) (hl : (4 : ℝ) ^ n ≤ p)
    (hq : q ^ 2 ≤ p) (hb : 0 < β) (hb' : β ≤ 1) (hi : β⁻¹ ≤ p)
    (ht : t⁻¹ ≤ p) :
    SeparateLaws.liftFactor V O (64/3 * q^2) +
      (ChargeModulus.rate β * (∑ e : Fin (n+1) × V, (4 : ℝ)^e.1.val))^2 / t ≤
        p ^ 14 := by
  have hp' : 0 ≤ p := by linarith
  have hu : 1 ≤ p := by linarith
  have hd : 2 * (64/3 * q^2) ≤ p^2 := by linarith [mul_le_mul_of_nonneg_right hp hp']
  have hc : 2 + (Fintype.card O : ℝ) + Fintype.card V ≤ p^2 := by
    linarith [mul_le_mul_of_nonneg_right hp hp']
  apply absorb (n := 13) hp
  · unfold SeparateLaws.liftFactor
    calc
      _ ≤ p^2 * p * p^2 := by gcongr
      _ = p^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)
  · have hr := rate_le hp hb' hi
    have hs := slots_le hp hV hl
    have hr' : 0 ≤ ChargeModulus.rate β := by unfold ChargeModulus.rate; positivity
    rw [div_eq_mul_inv, mul_comm _ t⁻¹]
    calc
      _ ≤ p * (p^2 * p^3)^2 := by gcongr
      _ = p^11 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)

private lemma modulus_le (hp : 1000 ≤ p) : ChargeModulus.flowFactor p p p ≤ p ^ 4 := by
  have hu : 1 ≤ p := by linarith
  have h₁ : p ≤ p^3 := le_self_pow₀ hu (by decide)
  have h₂ : p^2 ≤ p^3 := pow_le_pow_right₀ hu (by decide)
  unfold ChargeModulus.flowFactor
  have h₃ : 0 ≤ p^3 := by positivity
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hp h₃]

/-- Bound the exact flow repair coefficient, including the sum type of steps. -/
theorem factor_le (hp : 1000 ≤ p) (hV : (Fintype.card V : ℝ) ≤ p)
    (hO : (Fintype.card O : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p) :
    FlowCoordinates.factor V O (V ⊕ X) p ≤ p ^ 10 := by
  have hp' : 0 ≤ p := by linarith
  have hs : (Fintype.card (V ⊕ X) : ℝ) ≤ p^2 := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right hp hp']
  have hf := modulus_le hp
  have hf' : 0 ≤ ChargeModulus.flowFactor p p p := by
    unfold ChargeModulus.flowFactor
    positivity
  rw [FlowCoordinates.factor, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ p * (p * (p * p^2 * (p * p^4))) := by gcongr
    _ = _ := by ring

/-- The cost of changing row disagreement plus the route reward loss. -/
theorem repair_le (hp : 1000 ≤ p) (hV : (Fintype.card V : ℝ) ≤ p)
    (hO : (Fintype.card O : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hR : (Fintype.card R : ℝ) ≤ p) (ht : t⁻¹ ≤ p) :
    3 * (Fintype.card R : ℝ) * p^14 +
      (FlowCoordinates.factor V O (V ⊕ X) p)^2 / t ≤ p^30 := by
  have hu : 1 ≤ p := by linarith
  have hp' : 0 ≤ p := by linarith
  apply absorb (n := 29) hp
  · have h₃ : 3 ≤ p := by linarith
    calc
      _ ≤ p * p * p^14 := by gcongr
      _ = p^16 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)
  · have hf := factor_le hp hV hO hX
    have hf' := FlowCoordinates.factor_nonneg V O (V ⊕ X) hu
    rw [div_eq_mul_inv, mul_comm _ t⁻¹]
    calc
      _ ≤ p * (p^10)^2 := by gcongr
      _ = p^21 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)

end Penalties

section Dimensions
variable {p : ℕ}

/-- All five families of blocks, without requiring feasibility. -/
theorem product_blocks_le (hp : 1000 ≤ p) (hV : Fintype.card V ≤ p)
    (hO : Fintype.card O ≤ p) (hR : Fintype.card R ≤ p) :
    Fintype.card (GameProduct.Block R V O) ≤ p ^ 60 := by
  have hu : 1 ≤ p := by omega
  rw [GameProduct.card_block]
  calc
    _ ≤ p + (p + (p + (p * p + p * p))) := by gcongr
    _ ≤ p^2 * p := by
      have h : p ≤ p^2 := le_self_pow₀ hu (by decide)
      linarith only [h, Nat.mul_le_mul_left (p^2) hp]
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right hu (by decide)

/-- Count all entries, including the padded branch counts and dummy routes. -/
theorem product_entries_le (cap : X → ℕ) (cell : V → X → Prop)
    (hp : 1000 ≤ p) (hV : Fintype.card V ≤ p) (hO : Fintype.card O ≤ p)
    (hX : Fintype.card X ≤ p) (hR : Fintype.card R ≤ p) (hc : ∑ x, cap x ≤ p) :
    ∑ b, Fintype.card (GameProduct.I cap cell R O b) ≤ p ^ 60 := by
  have hu : 1 ≤ p := by omega
  apply (GameProduct.entries_le cap cell R O).trans
  calc
    _ ≤ p * 2 + (p * p + p * ((p + 1) + p * ((p + 1) * p))) +
        p * (p * (p * p + 1)) := by gcongr
    _ ≤ p^4 * p := by
      have h₁ : p ≤ p^4 := le_self_pow₀ hu (by decide)
      have h₂ : p^2 ≤ p^4 := Nat.pow_le_pow_right hu (by decide)
      have h₃ : p^3 ≤ p^4 := Nat.pow_le_pow_right hu (by decide)
      linarith only [h₁, h₂, h₃, Nat.mul_le_mul_left (p^4) hp]
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right hu (by decide)

end Dimensions
end OnlineMetricMatching.PathAllocation.SolverCaps
