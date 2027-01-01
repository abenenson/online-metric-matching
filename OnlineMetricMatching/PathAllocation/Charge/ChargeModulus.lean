module

public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulusRewards
public import OnlineMetricMatching.PathAllocation.Charge.RowCharge

/-!
# Deletion with separate local assignment laws

The decrement event on edge e has its own probability u' e. Offers and
charges still use the common destination law μ. `comparison_sum` gives the
individual square-root errors, `comparison` sums them using one discrepancy
bound, and `comparison_poly` uses uniform bounds on size and coefficients.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace OnlineMetricMatching.PathAllocation.ChargeModulus

open RowCharge

variable {Y S R V A K Ω O T D I J : Type*} [Fintype Y] [Fintype R] [Fintype V]
    [Fintype A] [Fintype K] [Fintype Ω] [Fintype O] [Fintype T] [Fintype D] [Fintype I]
    [Fintype J] {n : ℕ} {β δ C L E U : ℝ}

/-- The local decrement probability is a probability even when the table
does not agree with the common row law. -/
theorem event_mem {u : ℝ} (c : Coupling Ω n u) : u ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · refine le_trans ?_ c.event.le
    exact sum_nonneg fun a _ ↦ by split <;> simp [c.nonneg a]
  refine c.event.symm.le.trans (le_trans ?_ c.total.le)
  exact sum_le_sum fun a _ ↦ by split <;> simp [c.nonneg a]

/-- Per-unit-length coefficient for the discrepancy. -/
def rate (β : ℝ) := 1 + 4 * (100 / β + 3 * β)

omit [Fintype Y] in
theorem slope_bound (P : Prices Y J S) (e : J) : |P.slope e| ≤ P.r e := by
  have h := P.range_disc e
  have hl := P.lip e
  unfold Prices.slope
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl.1 h.1]
  linarith [mul_le_mul_of_nonneg_left hl.2 h.1,
    mul_nonneg (sub_nonneg.mpr h.2) (P.radius e)]

omit [Fintype Y] in
/-- Replace the local event by the common one in the one-edge estimate. -/
theorem edge (P : Prices Y J S) (hb : 0 < β) (e : J) {p q : ℝ}
    (c : Coupling Ω n p) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    P.term β e c c.post - P.term β e c c.pre ≤
      -(P.slope e * q) + (100 / β + 3 * β) * (P.r e * binEntropy q) +
        rate β * P.r e * √|p-q| := by
  have hp := event_mem c
  apply (P.term_change hb e hp c).trans
  have hl : |P.slope e * (p-q)| ≤ P.r e * √|p-q| := by
    rw [abs_mul]
    exact mul_le_mul (slope_bound P e) (unit_displacement hp hq le_rfl)
      (abs_nonneg _) (P.radius e)
  have hh := (abs_le.mp (binary hp hq le_rfl)).2
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (P.radius e))
    (show 0 ≤ 100 / β + 3 * β by positivity)
  unfold rate
  linarith only [(abs_le.mp hl).1, h]

variable (b : Row Y S R V A K) (μ : Law Y) {u' : R × V → ℝ}
    (c : ∀ e, Coupling Ω n (u' e))
    (z : ∀ e, Contest O (Unit ⊕ A × K) T D I δ C (b.P.r e) (b.newOffers μ e))

/-- Potential with the old local counts and the old maximizing routes. -/
def before (β m : ℝ) :=
  m * b.P.root + (∑ e, b.P.term β e (c e) (c e).pre) +
    ∑ e, 8 * β * b.P.disc e * (z e).oldValue

/-- Potential with the new local counts and any admissible new routes. -/
def after (β m : ℝ) :=
  (m-1) * b.P.root + (∑ e, b.P.term β e (c e) (c e).post) +
    ∑ e, 8 * β * b.P.disc e * (z e).newValue

/-- Local discrepancies are weighted by the length of the affected edge. -/
def residual (β : ℝ) (u' : R × V → ℝ) :=
  ∑ e, rate β * b.P.r e * √|u' e - b.u μ e|

/-- The ordinary payment at lifted prices, including the root unit. -/
theorem ordinary (hb : 0 < β) :
    -b.P.root + ∑ e, (b.P.term β e (c e) (c e).post - b.P.term β e (c e) (c e).pre) ≤
      -b.P.half + 2 * μ.avg (b.P.d b.P.x) +
        (100 / β + 3 * β) * b.H μ + residual b μ β u' := by
  apply (add_le_add le_rfl (sum_le_sum fun e _ ↦ edge b.P hb e (c e) (b.u_mem μ e))).trans
  rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum]
  unfold residual Row.H Row.u
  rw [μ.swap]
  have h := μ.mono b.P.payment
  simp only [Law.avg, mul_neg, mul_add, sum_add_distrib, sum_neg_distrib, ← sum_mul,
    μ.total, one_mul, mul_left_comm _ (2 : ℝ), ← mul_sum] at h
  unfold Law.avg
  linarith only [h]

/-- All new offer probabilities are still those of μ. Neither the old
nor the new count couplings enter the reward estimate. -/
theorem rewards (hb : 0 < β) (hs : β ≤ 1) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∑ e, 8 * β * b.P.disc e * ((z e).newValue - (z e).oldValue) ≤
      8 * factor δ C * (2 * b.binsCost μ + (1 + b.W * log b.M) * μ.avg (b.P.d b.P.x) +
        (1 + b.W) * b.H μ) :=
  b.rewards μ z hb hs hd hc

/-- Deletion with the actual discrepancies, including zero on padded slots. -/
theorem comparison_sum (h : Coefficients β δ C b.W b.M L) (m : ℝ) :
    after b μ c z β m - before b μ c z β m ≤
      -b.P.half + μ.avg (b.charge L) + residual b μ β u' := by
  have ho := ordinary b μ c h.beta
  have hr := rewards b μ z h.beta h.small h.delta h.code
  have hl := b.linearize μ h.distance h.entropy h.bins
  rw [sum_sub_distrib] at ho
  simp only [mul_sub, sum_sub_distrib] at hr
  unfold after before
  linarith only [ho,hr,hl]

/-- One upper bound on the event error works for every cell. -/
theorem residual_le (hb : 0 < β) (he : ∀ e, |u' e - b.u μ e| ≤ E) :
    residual b μ β u' ≤ rate β * (∑ e, b.P.r e) * √E := by
  rw [mul_sum, sum_mul]
  exact sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (sqrt_le_sqrt (he e))
    (mul_nonneg (by unfold rate; positivity) (b.P.radius e))

/-- Approximate row comparison at a common discrepancy E. -/
theorem comparison (h : Coefficients β δ C b.W b.M L) (m : ℝ)
    (he : ∀ e, |u' e - b.u μ e| ≤ E) :
    after b μ c z β m - before b μ c z β m ≤
      -b.P.half + μ.avg (b.charge L) + rate β * (∑ e, b.P.r e) * √E :=
  (comparison_sum b μ c z h m).trans (add_le_add le_rfl (residual_le b μ h.beta he))

/-- Explicit polynomial loss when U bounds the reciprocal parameter, the
number of slots and every length. No upper bound on E is needed. -/
theorem comparison_poly (h : Coefficients β δ C b.W b.M L) (m : ℝ)
    (he : ∀ e, |u' e - b.u μ e| ≤ E) (hi : β⁻¹ ≤ U)
    (hn : (Fintype.card (R × V) : ℝ) ≤ U) (hr : ∀ e, b.P.r e ≤ U) :
    after b μ c z β m - before b μ c z β m ≤
      -b.P.half + μ.avg (b.charge L) + (13 + 400*U) * U^2 * √E := by
  have hu : 0 ≤ U := (inv_pos.mpr h.beta).le.trans hi
  have hsum : ∑ e, b.P.r e ≤ U^2 := by
    apply (sum_le_sum fun e _ ↦ hr e).trans
    rw [sum_const, card_univ, nsmul_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right hn hu
  have hrate : rate β ≤ 13 + 400*U := by
    rw [rate, div_eq_mul_inv]
    linarith [h.small]
  apply (comparison b μ c z h m he).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul hrate hsum (sum_nonneg fun e _ ↦ b.P.radius e) (by positivity)) (sqrt_nonneg _))

/-- The same edge formula as for lifting, with an explicit padded tail table. -/
def tableTerm (P : Prices Y J S) (β : ℝ) (e : J) (p : Fin n → ℝ) :=
  P.disc e * P.r e * (∑ i, tailValue β (p i, P.b e / P.r e)) -
    (1 - P.disc e) * P.r e * ∑ i, p i

omit [Fintype Y] in
/-- Switch from a coupling marginal to its supplied tails. This also holds on
slots of length zero, where the edge Lipschitz inequalities force zero increment. -/
theorem term_fin (P : Prices Y J S) (β : ℝ) (e : J) {u : ℝ}
    (a : Coupling Ω n u) (N : Ω → ℕ) (p : Fin n → ℝ)
    (hp : ∀ i : Fin n, a.tail N i.val = p i) :
    P.term β e a N = tableTerm P β e p := by
  have he : P.r e * (P.b e / P.r e) = P.b e := by
    rcases (P.radius e).eq_or_lt with h|h
    · rw [← h, zero_mul]
      linarith [(P.lip e).1,(P.lip e).2]
    exact mul_div_cancel₀ _ h.ne'
  simp only [Prices.term, Prices.slope, Coupling.entropy, Coupling.variance,
    ← Fin.sum_univ_eq_sum_range, hp, tableTerm, tailValue, sum_add_distrib, ← mul_sum]
  linarith only [congrArg (fun w ↦ P.disc e * w * ∑ i, p i) he]

/-- The same total value for either prefix, using local tails directly. -/
def tableValue (P : Prices Y J S) (β m : ℝ) (p : J → Fin n → ℝ) (reward : J → ℝ) :=
  m * P.root + (∑ e, tableTerm P β e (p e)) + ∑ e, 8 * β * P.disc e * reward e

/-- Apply the comparison to the two given tables of padded tails, with
couplings serving only as witnesses for the transition. -/
theorem comparison_tails (h : Coefficients β δ C b.W b.M L) (m : ℝ)
    (he : ∀ e, |u' e - b.u μ e| ≤ E) (pre post : R × V → Fin n → ℝ)
    (hold : ∀ e i, (c e).tail (c e).pre i.val = pre e i)
    (hnew : ∀ e i, (c e).tail (c e).post i.val = post e i) :
    tableValue b.P β (m-1) post (fun e ↦ (z e).newValue) -
      tableValue b.P β m pre (fun e ↦ (z e).oldValue) ≤
      -b.P.half + μ.avg (b.charge L) + rate β * (∑ e, b.P.r e) * √E := by
  have hu := comparison b μ c z h m he
  simpa only [tableValue, before, after,
    fun e ↦ term_fin b.P β e (c e) (c e).pre (pre e) (hold e),
    fun e ↦ term_fin b.P β e (c e) (c e).post (post e) (hnew e)] using hu

end OnlineMetricMatching.PathAllocation.ChargeModulus
