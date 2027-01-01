module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.FlowCoordinates
public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulusRewards

/-!
# Repair at fixed prices and count tails

Trimming never adds visible flow. Its total cost controls every path,
including overlapping sets of routes. Apply the offer modulus before
summing over steps and edges. The tree term cancels exactly.
-/

@[expose] public section
noncomputable section

open Finset Real
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.FlowCoordinates

variable {V O I N : Type} [Fintype V] [Fintype O] [Fintype N]
    {T : LiftTree V N} {A : LiftState V O I} {u : Point V O}
    {β δ ρ U : ℝ} {f : V → ℝ} {z : V → O → V → V → ℝ}

/-- Only the two margins of the route table are constrained. -/
structure Margins (T : LiftTree V N) (A : LiftState V O I) : Prop where
  cap : ∀ v ∈ T.edges, ∀ o, 0 ≤ (A.routes v).cap o
  budget : ∀ v ∈ T.edges, ∀ o, (A.routes v).cap o ≤ 2 * (A.routes v).weight o
  mean : ∀ t, 0 ≤ T.mean t

variable (hu : IsPoint u) (hm : Margins T A)

include hu hm in
theorem repair :
    ∃ z, LiftPlans T A z ∧ (∀ v ∈ T.edges, z v ≤ decode A u v) ∧
      (∑ v ∈ T.edges, (allocated (collapse (decode A u v)) - allocated (collapse (z v)))) ≤
        violation T A u ∧
      ∀ v ∈ T.edges, ∀ o path,
        |routeFlow o path (decode A u v) - routeFlow o path (z v)| ≤ violation T A u := by
  have localRepair (v : V) (hv : v ∈ T.edges) :=
    Routed.repair (z := decode A u v) (edge := (A.routes v).edge)
      (allowed := fun _ ↦ (A.routes v).allowed)
      (fun o ↦ nonneg hu ((hm.cap v hv o).trans (hm.budget v hv o)))
      (fun o t d h ↦ support A u v o t d fun he ↦ h he.2)
      (fun o t h ↦ sum_eq_zero fun d _ ↦ support A u v o t d fun he ↦ h he.1)
      (hm.cap v hv) hm.mean
  choose! z hz hl hv hp using localRepair
  refine ⟨z, hz, hl, sum_le_sum hv, fun v h o path ↦ (hp v h o path).trans ?_⟩
  apply (hv v h).trans
  unfold violation
  refine single_le_sum (f := fun w ↦ flowViolation (A.routes w).cap T.mean
    (collapse (decode A u w))) ?_ h
  intro w _
  exact add_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- Uniform bounds on the coefficients that actually occur. No logarithm
estimate is required on a padded offer. -/
structure Bounds (T : LiftTree V N) (A : LiftState V O I) (β δ ρ U : ℝ) : Prop where
  one : 1 ≤ U
  delta : 0 < δ
  small : δ ≤ 1
  inv : δ⁻¹ ≤ U
  weight : ∀ v ∈ T.edges, ∀ o, 2 * (A.routes v).weight o ≤ U
  log : ∀ v ∈ T.edges, ∀ o, 0 < (A.routes v).weight o →
    |Real.log (2 * (A.routes v).weight o)| ≤ U
  discount : ∀ v ∈ T.edges, |8 * β * ρ ^ A.count v| ≤ U
  step : ∀ v ∈ T.edges, ∀ i,
    |liftCoeff δ ((A.routes v).level i) * (A.routes v).len i| ≤ U

variable [Fintype I] (hb : Bounds T A β δ ρ U)
    (hf : ∀ v ∈ T.edges, (A.routes v).Fits f)

/-- One factor for each sum and each multiplier in the value. -/
def factor (V O I : Type) [Fintype V] [Fintype O] [Fintype I] (U : ℝ) : ℝ :=
  Fintype.card V * (U * (Fintype.card (O × I) * (U * ChargeModulus.flowFactor U U U)))

private lemma flow_nonneg (h : 1 ≤ U) : 0 ≤ ChargeModulus.flowFactor U U U := by
  have : 0 ≤ U := zero_le_one.trans h
  unfold ChargeModulus.flowFactor
  positivity

theorem factor_nonneg (V O I : Type) [Fintype V] [Fintype O] [Fintype I] (h : 1 ≤ U) :
    0 ≤ factor V O I U := by
  have := flow_nonneg h
  have : 0 ≤ U := zero_le_one.trans h
  unfold factor
  positivity

private lemma sum_bound {J : Type} [Fintype J] {s : Finset J} {a b : J → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ j ∈ s, |a j - b j| ≤ C) :
    |∑ j ∈ s, a j - ∑ j ∈ s, b j| ≤ Fintype.card J * C := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hc

private lemma mul_bound {a b c C : ℝ} (hc : |c| ≤ U) (h : |a - b| ≤ C) :
    |c * a - c * b| ≤ U * C := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hc h (abs_nonneg _) ((abs_nonneg _).trans hc)

omit [Fintype I] [Fintype O] [Fintype N] in
include hb in
private lemma offer_bound {v : V} (hv : v ∈ T.edges) (o : O) {x y s E : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * (A.routes v).weight o))
    (hy : y ∈ Set.Icc 0 (2 * (A.routes v).weight o))
    (hs : s ∈ priceRange) (he : |x-y| ≤ E) :
    |offerReward δ ((A.routes v).weight o) (x,s) -
      offerReward δ ((A.routes v).weight o) (y,s)| ≤ ChargeModulus.flowFactor U U U * √E := by
  have hw : 0 ≤ (A.routes v).weight o := by linarith only [hx.1,hx.2]
  rcases hw.eq_or_lt with h | h
  · rw [← h] at hx hy ⊢
    rw [ChargeModulus.offer_zero δ s s hx hy]
    exact mul_nonneg (flow_nonneg hb.one) (sqrt_nonneg _)
  simpa only [sub_self, abs_zero, mul_zero, add_zero] using
    ChargeModulus.offer hb.delta hb.small hb.inv hb.one (hb.weight v hv o)
      (hb.log v hv o h) hx hy hs hs he

include hu hm hb hf in
/-- The same estimate applies to any feasible comparison within path
distance E. No relation between different offers' extensions is needed. -/
theorem value_bound (hz : LiftPlans T A z) {E : ℝ}
    (hp : ∀ v ∈ T.edges, ∀ o path,
      |routeFlow o path (decode A u v) - routeFlow o path (z v)| ≤ E) :
    |liftValue T A β δ ρ f (decode A u) - liftValue T A β δ ρ f z| ≤
      factor V O I U * √E := by
  have hU : 0 ≤ U := zero_le_one.trans hb.one
  have hF := flow_nonneg hb.one
  unfold liftValue factor
  rw [add_sub_add_left_eq_sub]
  conv_rhs => simp only [mul_assoc]
  apply sum_bound (by positivity)
  intro v hv
  rw [add_sub_add_left_eq_sub]
  apply mul_bound (hb.discount v hv)
  unfold LiftRoutes.reward routeReward
  apply sum_bound (by positivity)
  intro j _
  apply mul_bound (hb.step v hv j.2)
  exact offer_bound hb hv j.1
    (path_mem hu ((hm.cap v hv j.1).trans (hm.budget v hv j.1)) _)
    ((hz v hv).routeFlow_mem j.1 _ (hm.budget v hv j.1))
    (hf v hv j.2) (hp v hv j.1 _)

include hu hm hb hf in
/-- Repair on real edges at the same prices, tails, mass and discounts. -/
theorem repair_value :
    ∃ z, LiftPlans T A z ∧
      (∀ v ∈ T.edges, ∀ o path,
        |routeFlow o path (decode A u v) - routeFlow o path (z v)| ≤ violation T A u) ∧
      |liftValue T A β δ ρ f (decode A u) - liftValue T A β δ ρ f z| ≤
        factor V O I U * √(violation T A u) := by
  obtain ⟨z,hz,_,_,hp⟩ := repair hu hm
  exact ⟨z,hz,hp,value_bound hu hm hb hf hz hp⟩

end OnlineMetricMatching.PathAllocation.FlowCoordinates
