module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeSum

/-!
# Deterministic row comparison

`Row.comparison` charges one row after extending prices from live leaves.
The only allocation optimality needed is on the smaller prefix. For the
larger one choose any feasible routes with the stated code estimates, in
particular maximizing routes. The count couplings are local to each edge.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace OnlineMetricMatching.PathAllocation.RowCharge

/-- Numerical bounds used to absorb the distance, entropy and bin coefficients. -/
structure Coefficients (β δ C W M L : ℝ) : Prop where
  beta : 0 < β
  small : β ≤ 1
  delta : 0 < δ
  code : 0 ≤ C
  distance : 2 + 8 * factor δ C * (1 + W * log M) ≤ L ^ 10
  entropy : 100 / β + 3 * β + 8 * factor δ C * (1 + W) ≤ L ^ 10
  bins : 16 * factor δ C ≤ L ^ 10

namespace Row

variable {Y S R V A K Ω O T D I : Type*} [Fintype Y] [Fintype R] [Fintype V]
    [Fintype A] [Fintype K] [Fintype Ω] [Fintype O] [Fintype T] [Fintype D] [Fintype I]
    {n : ℕ} {β δ C L : ℝ} (b : Row Y S R V A K) (μ : Law Y)
    (c : ∀ e, Coupling Ω n (b.u μ e))
    (z : ∀ e, Contest O (Unit ⊕ A × K) T D I δ C (b.P.r e) (b.newOffers μ e))

/-- Old potential at the extended prices with remaining total m. -/
def before (β m : ℝ) :=
  m * b.P.root + (∑ e, b.P.term β e (c e) (c e).pre) +
    ∑ e, 8 * β * b.P.disc e * (z e).oldValue

/-- New potential evaluated on the supplied allocations after one unit of service. -/
def after (β m : ℝ) :=
  (m - 1) * b.P.root + (∑ e, b.P.term β e (c e) (c e).post) +
    ∑ e, 8 * β * b.P.disc e * (z e).newValue

include z in
/-- Only the common row law enters the reward estimate. -/
theorem rewards (hb : 0 < β) (hs : β ≤ 1) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∑ e, 8 * β * b.P.disc e * ((z e).newValue - (z e).oldValue) ≤
      8 * factor δ C * (2 * b.binsCost μ + (1 + b.W * log b.M) * μ.avg (b.P.d b.P.x) +
        (1 + b.W) * b.H μ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (b.bills μ) (by unfold factor; positivity))
  rw [mul_sum]
  refine sum_le_sum fun e _ ↦ (z e).change hd hc (b.P.radius e) ?_ ?_ ?_ ?_
  · rintro (_|⟨a,k⟩)
    · exact zero_le_one
    exact (b.lev e.1).nn a k
  · rintro (_|⟨a,k⟩)
    · exact (b.lev e.1).cross_unit μ e.2
    exact (b.lev e.1).event_unit μ e.2 a
  · rw [b.length]
    rintro (_|⟨a,k⟩)
    · exact le_rfl
    exact (b.lev e.1).large a k
  · have h := b.P.range_disc e
    exact ⟨mul_nonneg (by positivity) h.1, (mul_le_of_le_one_right
      (by positivity) h.2).trans (by linarith)⟩

/-- Nonlinear comparison before charging against the mark and cell references.
The bound displays separately the constants on distance, cell entropy and bins. -/
theorem estimate (hb : 0 < β) (hs : β ≤ 1) (hd : 0 < δ) (hc : 0 ≤ C) (m : ℝ) :
    b.after μ c z β m - b.before μ c z β m ≤
      -b.P.half + ((2 + 8 * factor δ C * (1 + b.W * log b.M)) * μ.avg (b.P.d b.P.x) +
        (100 / β + 3 * β + 8 * factor δ C * (1 + b.W)) * b.H μ +
        16 * factor δ C * b.binsCost μ) := by
  have ho := b.P.ordinary hb μ (b.u_mem μ) c
  have hr := b.rewards μ z hb hs hd hc
  rw [sum_sub_distrib] at ho
  simp only [mul_sub, sum_sub_distrib] at hr
  unfold after before H
  unfold H at hr
  unfold u at hr ⊢
  linarith only [ho,hr]

/-- Deterministic comparison (3). The same function of the destination
pays for every row law and every admissible coupling and allocation. -/
theorem comparison (h : Coefficients β δ C b.W b.M L) (m : ℝ) :
    b.after μ c z β m - b.before μ c z β m ≤ -b.P.half + μ.avg (b.charge L) :=
  (b.estimate μ c z h.beta h.small h.delta h.code m).trans
    (add_le_add le_rfl (b.linearize μ h.distance h.entropy h.bins))

end Row
end OnlineMetricMatching.PathAllocation.RowCharge
