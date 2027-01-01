module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowCharge
public import OnlineMetricMatching.PathAllocation.Transfer.TwoPass

/-!
# Uniform cost of a sampled row

Both sites and the mark are fixed before sampling. The ball estimate applies to
the refined names, and the budget estimate uses exactly the menu's dyadic lower
endpoints. No independence between these two costs is needed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRow

open Finset
open scoped Classical BigOperators
open SampleMenu (B bins lo)
open SampleTree (K L depth)
open ReferenceCost (target mem_names)

/-- Constants from the weighted ball and offer budget estimates. -/
def constant : ℝ := 20 * (320/3) + 65 * (160000 * (320/3))

theorem constant_pos : 0 < constant := by unfold constant; norm_num

theorem K_eq {k : ℕ} (hk : 1 ≤ k) : K k = TwoPass.K k := by
  have h : 0 ≤ Real.log k / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Real.log_nonneg (by norm_num))
  unfold SampleTree.K bits TwoPass.K Real.logb
  rw [natCast_ceil_eq_intCast_ceil h]

theorem L_eq {k : ℕ} (hk : 1 ≤ k) : (L k : ℝ) = TwoPass.L k := by
  simp only [SampleTree.L, Nat.cast_add, Nat.cast_one, K_eq hk, TwoPass.L, Real.logb]

private theorem K_nn {k : ℕ} (hk : 1 ≤ k) : 0 ≤ K k := by
  rw [K_eq hk]
  exact zero_le_one.trans ((TwoPass.scales hk).star_one.trans (TwoPass.scales hk).star_K)

variable {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    (D : SiteMetric X) {k : ℕ} (hd : ∀ a b, dist a b = (D.dist a b : ℝ))
    (hb : ∀ a b, D.dist a b ≤ k^2) (hk : 1 ≤ k) (hc : Fintype.card X ≤ k)
    (x y : X) {R : ℝ} (hR : 1 / (k : ℝ) ≤ R)

include hd hk hc hR in
private theorem marked_balls (j : ℕ) :
    (𝔼 ω : Tape X (topLevel k+1), ∑ i, (4:ℝ)^i.val *
      ReferenceCost.score (refinedHit D ω x R i j)) ≤ 320/3 * K k * (R * 2^j) := by
  have := positive k R hk hR
  refine le_trans ?_ ((SampleTree.estimates D hd hc x (topLevel k+1)).refined
    (R * 2^j) (by positivity))
  apply le_of_eq
  refine expect_congr rfl fun ω _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp [refinedHit, ReferenceCost.score, ReferenceCost.names, OfferBudget.level,
    OfferBudget.splitAt, mark, count, ball, SampleTree.budgetTape]
  congr 1

include hd hb hk hc hR in
theorem tree_bound :
    (𝔼 ω : Tape X (topLevel k+1), treePart D ω k x R y) ≤
      20 * (320/3 * K k) * target R (dist x y) := by
  have hr := positive k R hk hR
  exact ReferenceCost.tree_bound (fun i : Fin (topLevel k+1) ↦ (4:ℝ)^i.val)
    (fun _ ↦ by positivity) (fun ω ↦ refinedHit D ω x R)
    (fun ω i ↦ D.refined ω i x) (fun ω i ↦ D.refined ω i y)
    (mul_nonneg (by norm_num) (K_nn hk)) hr dist_nonneg (last k)
    (covers D k x R hd hb hk hR y)
    (fun _ _ _ ↦ mem_names _ _ (by rw [dist_self]; positivity))
    (fun _ _ _ h ↦ mem_names _ _ h) (marked_balls D hd hk hc x hR)

include hd hk hc hR in
theorem bin_bound :
    (𝔼 ω : Tape X (topLevel k+1), binPart D ω k (depth k) x R y) ≤
      65 * (160000 * (320/3) * K k * (L k : ℝ)^2) * target R (dist x y) := by
  have := K_nn hk
  exact ReferenceCost.bins_bound (fun a : B k ↦ a.val) (fun _ _ h ↦ Subtype.ext h)
    (fun ω : Tape X (topLevel k+1) ↦ F D ω k (depth k) x)
    (positive k R hk hR) dist_nonneg (by positivity)
    (fun a ↦ SampleTree.expected_budget_ceil D hd hc x (SampleMenu.lo_pos a))
    (bins k x y) (fun a h ↦ ((SampleMenu.bins_some k x y a).mp h).1)

include hd hb hk hc hR in
/-- Estimate (4) for the sampled hierarchy, allowing enlargement of the secondary power. -/
theorem charge_bound_pow (p : ℕ) (hp : 12 ≤ p) :
    (𝔼 ω : Tape X (topLevel k+1), charge D ω k (depth k) x R y) ≤
      constant * TwoPass.K k * TwoPass.L k ^ p * (R + TwoPass.loss (dist x y) R) := by
  have ht := tree_bound D hd hb hk hc x y hR
  have hf := bin_bound D hd hk hc x y hR
  unfold charge
  rw [← mul_expect, expect_add_distrib, ← K_eq hk, ← L_eq hk]
  refine (mul_le_mul_of_nonneg_left (add_le_add ht hf) (by positivity : 0 ≤ (L k : ℝ)^10)).trans ?_
  have hl : 1 ≤ (L k : ℝ) := by simp [SampleTree.L]
  have hn := (positive k R hk hR).le.trans (ReferenceCost.mark_le_target
    (dist_nonneg (x := x) (y := y)))
  have h := mul_nonneg (K_nn hk) hn
  have h₁ := pow_le_pow_right₀ hl (show 10 ≤ p by omega)
  have h₂ := pow_le_pow_right₀ hl hp
  rw [show (12:ℕ) = 10+2 by decide, pow_add] at h₂
  change _ ≤ constant * K k * (L k : ℝ)^p * target R (dist x y)
  unfold constant
  linarith only [mul_le_mul_of_nonneg_right h₁ h, mul_le_mul_of_nonneg_right h₂ h]

include hd hb hk hc hR in
/-- The fixed-destination bound at power twelve in the primitive's units. -/
theorem charge_bound :
    (𝔼 ω : Tape X (topLevel k+1), charge D ω k (depth k) x R y) ≤
      constant * TwoPass.K k * TwoPass.L k ^ 12 * (R + TwoPass.loss (dist x y) R) :=
  charge_bound_pow D hd hb hk hc x y hR 12 le_rfl

include hd hb hk hc in
/-- A single shared tape suffices for all rows of a fixed labeled comparison. -/
theorem charge_sum {S : Type} {m : ℕ} (v : S → X) (xs : Fin m → X) (r : Fin m → ℝ)
    (hr : TwoPass.Valid k r) (b : Fin m → S) (p : ℕ) (hp : 12 ≤ p) :
    (𝔼 ω : Tape X (topLevel k+1), ∑ i, charge D ω k (depth k) (xs i) (r i) (v (b i))) ≤
      constant * TwoPass.K k * TwoPass.L k ^ p *
        ∑ i, (r i + TwoPass.loss (TwoPass.lengths v xs b i) (r i)) := by
  rw [expect_sum_comm, mul_sum]
  exact sum_le_sum fun i _ ↦ charge_bound_pow D hd hb hk hc (xs i) (v (b i)) (hr i).1 p hp

end OnlineMetricMatching.PathAllocation.SampleRow
