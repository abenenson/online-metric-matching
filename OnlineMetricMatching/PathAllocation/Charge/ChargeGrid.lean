module

public import OnlineMetricMatching.PathAllocation.Charge.ChargeGridLoss
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRow

/-!
# A finite upper charge

The sampled row uses two logarithmic losses. Replacing both by their
finite upper endpoints gives a charge with the same fixed payments.
`charge_bounds` controls the height and the one-sided error simultaneously.
`charge_sum` accounts for this error on one shared tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ChargeGrid
open Finset
open scoped Classical BigOperators
open SampleTree (L depth)
open SampleMenu (B lo bins)
open OfferBudget (level_pos)
open RowCharge (xi referenceLaw)
open SampleRow (last refinedHit F)

open ReferenceCost (cut)

section Evaluation

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
    (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (R : ℝ)

/-- Cost on the refined names, with a finite loss at each level. -/
def treePart (y : X) :=
  ∑ i : Fin (n+1), (4:ℝ)^i.val * (cut (D.refined ω i x) (D.refined ω i y) +
    2 * loss k (referenceLaw (refinedHit D ω x R i) (last k) (D.refined ω i y)))

def binLoss (f ξ : B k → ℝ) : Option (B k) → ℝ
  | none => 0
  | some u => f u * loss k (ξ u)

/-- Fixed bin payments are unchanged. Only a selected bin adds a loss. -/
def binPart (y : X) :=
  (∑ u : B k, xi (lo u) R * F D ω k J x u) +
    binLoss k (F D ω k J x) (fun u ↦ xi (lo u) R) (bins k x y)

def charge (y : X) :=
  (L k : ℝ)^10 * (treePart D ω k x R y + binPart D ω k J x R y)

/-- Evaluation from the sampled table, with no prices or available-site set. -/
theorem charge_eval (y : X) :
    charge D ω k J x R y =
      let f := fun u : B k ↦ ∑ i, ∑ c, SampleMenu.weight D ω k J x i u c *
        SampleMenu.budget D ω k J x i u c
      (L k : ℝ)^10 *
        ((∑ i : Fin (n+1), (4:ℝ)^i.val * (cut (D.refined ω i x) (D.refined ω i y) +
          2 * -LogSeries.lower (referenceLaw (refinedHit D ω x R i) (last k)
            (D.refined ω i y)) (terms k))) +
        ((∑ u : B k, xi (lo u) R * f u) +
          match bins k x y with
          | none => 0
          | some u => f u * -LogSeries.lower (xi (lo u) R) (terms k))) := by
  simp only [SampleMenu.total_budget, charge, treePart, binPart, loss, SampleRow.F]
  cases bins k x y <;> rfl

end Evaluation

/- Track the same envelope for the value and for the error multiplied
by the precision denominator. This avoids repeating each calculation. -/
private structure Estimate (k n : ℕ) (a b : ℝ) : Prop where
  lower : a ≤ b
  error : b ≤ a + P k n / P k 200
  height : b ≤ P k n

namespace Estimate
variable {k m n : ℕ} {a b c d : ℝ}

private theorem fixed (ha : a ≤ P k n) : Estimate k n a a :=
  ⟨le_rfl, le_add_of_nonneg_right (div_nonneg (pos ..).le (pos ..).le), ha⟩

private theorem log_loss (h : 1 / P k 42 ≤ a ∧ a ≤ 1) :
    Estimate k 42 (RowCharge.loss a) (loss k a) := by
  obtain ⟨hl,he,hu⟩ := loss_bounds h
  exact ⟨hl, he.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (oneP ..) (pos ..).le)), hu⟩

private theorem widen (e : Estimate k n a b) (h : n ≤ m) : Estimate k m a b :=
  ⟨e.lower, e.error.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (monoP k h) (pos ..).le)), e.height.trans (monoP k h)⟩

private theorem add (hk : 1 ≤ k) (e : Estimate k n a b) (f : Estimate k n c d) :
    Estimate k (1+n) (a+c) (b+d) := by
  refine ⟨add_le_add e.lower f.lower, (add_le_add e.error f.error).trans ?_,
    addP hk e.height f.height⟩
  rw [add_add_add_comm, ← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (addP hk le_rfl le_rfl) (pos ..).le)

private theorem scale (hc : 0 ≤ c) (hu : c ≤ P k m) (e : Estimate k n a b) :
    Estimate k (m+n) (c*a) (c*b) := by
  have ht := mulP hu (le_refl (P k n)) (pos ..).le
  refine ⟨mul_le_mul_of_nonneg_left e.lower hc,
    (mul_le_mul_of_nonneg_left e.error hc).trans ?_,
    (mul_le_mul_of_nonneg_left e.height hc).trans ht⟩
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right ht (pos ..).le)

private theorem sum {I : Type} [Fintype I] {f g : I → ℝ}
    (hc : (Fintype.card I : ℝ) ≤ P k m) (e : ∀ i, Estimate k n (f i) (g i)) :
    Estimate k (m+n) (∑ i, f i) (∑ i, g i) := by
  refine ⟨sum_le_sum fun i _ ↦ (e i).lower,
    (sum_le_sum (s := univ) fun i _ ↦ (e i).error).trans ?_, sumP hc fun i ↦ (e i).height⟩
  rw [sum_add_distrib, ← sum_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sumP hc (fun _ ↦ le_refl (P k n))) (pos ..).le)

end Estimate

variable {X : Type} [Fintype X] [MetricSpace X] {k : ℕ}
    (D : SiteMetric X) (ω : Tape X (topLevel k+1)) (J : ℕ)
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ))
    (hb : ∀ a b, D.dist a b ≤ k^2) (hk : 1 ≤ k) (hc : Fintype.card X ≤ k)
    (x y : X) {R : ℝ} (hR : 1 / (k:ℝ) ≤ R) (hu : R ≤ (k:ℝ)^4)

include hd hb hk hc hR in
private theorem tree_estimate :
    Estimate k 54 (SampleRow.treePart D ω k x R y) (treePart D ω k x R y) := by
  unfold SampleRow.treePart treePart
  refine Estimate.sum (n := 49) (levels_card hk) fun i ↦
    Estimate.scale (n := 44) (level_pos i).le (level_bounds hk i).2 ?_
  have h₂ := constP hk (by norm_num : (2:ℝ) ≤ 2^1)
  refine Estimate.add (n := 43) hk (Estimate.fixed ?_)
    (Estimate.scale (by norm_num) h₂ (Estimate.log_loss (reference_bounds hk D ω hd hb hc x y hR i)))
  exact le_trans (by unfold cut; split <;> norm_num : cut _ _ ≤ 2)
    (h₂.trans (monoP k (by decide)))

include hk hc hR hu in
private theorem bin_estimate :
    Estimate k 84 (SampleRow.binPart D ω k J x R y) (binPart D ω k J x R y) := by
  unfold SampleRow.binPart binPart
  have hf := F_bounds hk D ω J x
  refine Estimate.add (n := 83) hk (Estimate.fixed ?_) ?_
  · refine le_trans (sumP (n := 41) (bins_card hk) fun u ↦ ?_) (monoP k (by decide))
    exact (mul_le_of_le_one_left (hf u hc).1 (xi_bounds hk hR hu u).2).trans (hf u hc).2
  · cases bins k x y with
    | none => exact Estimate.fixed (pos ..).le
    | some u =>
      exact Estimate.scale (hf u hc).1 (hf u hc).2 (Estimate.log_loss (xi_bounds hk hR hu u))

include hd hb hk hc hR hu in
/-- Uniform approximation for every destination and every menu depth. -/
theorem charge_bounds :
    SampleRow.charge D ω k J x R y ≤ charge D ω k J x R y ∧
    charge D ω k J x R y ≤ SampleRow.charge D ω k J x R y + 1 / (k:ℝ)^20 ∧
    0 ≤ charge D ω k J x R y ∧ charge D ω k J x R y ≤ ((k:ℝ)+1)^200 := by
  have hl : (L k:ℝ)^10 ≤ P k 70 := by
    have h := pow_le_pow_left₀ (by positivity) (L_bound hk) 10
    rwa [P, ← pow_mul] at h
  have e : Estimate k 155 (SampleRow.charge D ω k J x R y) (charge D ω k J x R y) :=
    Estimate.scale (by positivity) hl (Estimate.add hk
      ((tree_estimate D ω hd hb hk hc x y hR).widen (by decide : 54 ≤ 84))
      (bin_estimate D ω J hk hc x y hR hu))
  refine ⟨e.lower, e.error.trans (add_le_add le_rfl ?_),
    (SampleRow.charge_nonneg D ω k J x R hd hb hk hR y).trans e.lower,
    e.height.trans (monoP k (by decide : 155 ≤ 200))⟩
  have : 0 < k := hk
  rw [div_le_div_iff₀ (pos ..) (by positivity), one_mul]
  exact (mulP (le_refl (P k 155)) (powP (k := k) 20) (by positivity)).trans
    (monoP k (by decide))

include hd hb hk hc in
/-- The expected cost increases by at most one error allowance per row. -/
theorem charge_sum [DecidableEq X] {S : Type} {m : ℕ} (v : S → X) (xs : Fin m → X)
    (r : Fin m → ℝ) (hr : TwoPass.Valid k r) (b : Fin m → S) (p : ℕ) (hp : 12 ≤ p) :
    (𝔼 ω : Tape X (topLevel k+1), ∑ i, charge D ω k (depth k) (xs i) (r i) (v (b i))) ≤
      SampleRow.constant * TwoPass.K k * TwoPass.L k ^ p *
        (∑ i, (r i + TwoPass.loss (TwoPass.lengths v xs b i) (r i))) + m / (k:ℝ)^20 := by
  have h (ω : Tape X (topLevel k+1)) :
      (∑ i, charge D ω k (depth k) (xs i) (r i) (v (b i))) ≤
      (∑ i, SampleRow.charge D ω k (depth k) (xs i) (r i) (v (b i))) + m / (k:ℝ)^20 := by
    refine (sum_le_sum (s := univ) fun i _ ↦
      (charge_bounds D ω (depth k) hd hb hk hc (xs i) (v (b i)) (hr i).1 (hr i).2).2.1).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, mul_one]
  refine (expect_le_expect (s := univ) fun ω _ ↦ h ω).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty]
  exact add_le_add (SampleRow.charge_sum D hd hb hk hc v xs r hr b p hp) le_rfl

end OnlineMetricMatching.PathAllocation.ChargeGrid
