module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeMark

/-!
# From level estimates to the linear payment

`Row.bills` counts each parameter's budget just once. `Row.linearize` uses
the cell code and the mark to price the three resulting terms.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RowCharge

variable {Y S R V A K : Type*} [Fintype Y] [Fintype R] [Fintype V] [Fintype A] [Fintype K]

/-- Indicator of crossing the edge into v. -/
def crossing (home dest v : V) : ℝ :=
  if v = home then 1 - (if dest = v then 1 else 0) else if dest = v then 1 else 0

/-- Fixed inputs of a row. R indexes levels and V indexes cells within each
level, with zero-mass padding allowed. The last identity expresses tree
distance as the length of the separating edges. -/
structure Row (Y S R V A K : Type*) [Fintype R] [Fintype V] [Fintype A] [Fintype K] where
  P : Prices Y (R × V) S
  mark : ℝ
  positive : 0 < mark
  lower : A → ℝ
  scale : ∀ a, 0 < lower a
  bins : Y → Option A
  W : ℝ
  width : 0 ≤ W
  M : ℝ
  names : 1 ≤ M
  count : (Fintype.card A : ℝ) ≤ M
  lev : R → Level Y V A K P.x bins W
  length : ∀ e, P.r e = (lev e.1).r
  visits : ∀ e y, P.visit e y = if (lev e.1).cell y = e.2 then 1 else 0
  distance : ∀ y, ∑ e : R × V, P.r e *
    crossing ((lev e.1).cell P.x) ((lev e.1).cell y) e.2 = P.d P.x y

namespace Row

variable (b : Row Y S R V A K) (μ : Law Y)

/-- Total budget of a distance bin. -/
def F (a : A) := ∑ j, (b.lev j).F a

/-- Tangency point from the supplied mark. -/
def ξ (a : A) := xi (b.lower a) b.mark

/-- The reference loss along the destination path. -/
def pathLoss (y : Y) := ∑ j, (b.lev j).r * loss ((b.lev j).ref ((b.lev j).cell y))

/-- The charge (7) does not take the row law or any allocation as input. -/
def charge (L : ℝ) (y : Y) :=
  L ^ 10 * (b.P.d b.P.x y + 2 * b.pathLoss y + (∑ a, b.ξ a * b.F a) +
    binLoss b.F b.ξ (b.bins y))

omit [Fintype Y] in
theorem charge_nonneg (L : ℝ) (y : Y) : 0 ≤ b.charge L y := by
  have hF (a) : 0 ≤ b.F a := sum_nonneg fun j _ ↦ (b.lev j).F_nn a
  have hx (a) : b.ξ a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(xi_mem (b.scale a) b.positive).1.le, (xi_mem (b.scale a) b.positive).2⟩
  have hpath : 0 ≤ b.pathLoss y := by
    refine sum_nonneg fun j _ ↦ mul_nonneg (b.lev j).radius (loss_nonneg
      ⟨(b.lev j).ref_nn _, ?_⟩)
    exact (single_le_sum (fun v _ ↦ (b.lev j).ref_nn v) (mem_univ _)).trans (b.lev j).ref_sum
  have hbin : ∀ o, 0 ≤ binLoss b.F b.ξ o := by
    rintro (_|a)
    · exact le_rfl
    exact mul_nonneg (hF a) (loss_nonneg (hx a))
  exact mul_nonneg (by positivity) (add_nonneg (add_nonneg
    (add_nonneg (b.P.nonneg _ _) (mul_nonneg (by norm_num) hpath))
      (sum_nonneg fun a _ ↦ mul_nonneg (hx a).1 (hF a))) (hbin _))

/-- Cell membership probabilities. -/
def u (e : R × V) := μ.avg (b.P.visit e)

theorem u_eq (e : R × V) : b.u μ e = μ.prob (b.lev e.1).cell e.2 := by
  simp only [u, Law.prob, Law.avg, b.visits]

theorem u_mem (e : R × V) : b.u μ e ∈ Set.Icc (0 : ℝ) 1 := by
  rw [u_eq]
  exact μ.unit _ _

/-- Binary entropy cost over the whole tree. -/
def H := ∑ e, b.P.r e * binEntropy (b.u μ e)

/-- The nonlinear bin cost. -/
def binsCost := ∑ a, b.F a * (μ.bin b.bins a + negMulLog (μ.bin b.bins a))

private theorem H_eq : b.H μ = ∑ j, (b.lev j).uncertainty μ := by
  simp only [H, Fintype.sum_prod_type, b.length, u_eq, Level.uncertainty]

private theorem travel_eq : ∑ j, (b.lev j).travel μ = μ.avg (b.P.d b.P.x) := by
  let c := fun (e : R × V) y ↦
    crossing ((b.lev e.1).cell b.P.x) ((b.lev e.1).cell y) e.2
  have hc (e : R × V) : (b.lev e.1).cross μ e.2 = μ.avg (c e) := by
    by_cases h : e.2 = (b.lev e.1).cell b.P.x
    · simp only [c, crossing, Level.cross, ite_eq_left h, Law.prob, Law.avg, mul_sub,
        sum_sub_distrib, mul_one, μ.total]
    simp only [c, crossing, Level.cross, ite_eq_right h, Law.prob]
  have h := μ.swap b.P.r c
  have hd : (fun y ↦ ∑ e, b.P.r e * c e y) = b.P.d b.P.x := funext b.distance
  rw [hd, Fintype.sum_prod_type] at h
  simpa only [← hc, b.length, Level.travel] using h

/-- All offers of the inserted row at a single edge. -/
def newOffers (e : R × V) := (b.lev e.1).offers μ e.2

/-- Summed version of the one-level bill. -/
theorem bills :
    ∑ e, (b.newOffers μ e).bill (b.P.r e) ≤
      2 * b.binsCost μ + (1 + b.W * log b.M) * μ.avg (b.P.d b.P.x) +
      (1 + b.W) * b.H μ := by
  have h := sum_le_sum (s := univ) fun j _ ↦
    (b.lev j).bill_le μ b.names b.count b.width
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    b.travel_eq, ← b.H_eq] at h
  conv_rhs at h => rw [sum_comm]
  simpa only [Fintype.sum_prod_type, newOffers, b.length, binsCost, F, sum_mul] using h

theorem H_le : b.H μ ≤ 2 * μ.avg b.pathLoss := by
  have h := sum_le_sum (s := univ) fun j _ ↦
    mul_le_mul_of_nonneg_left ((b.lev j).reference μ) (b.lev j).radius
  rw [H_eq]
  unfold Level.uncertainty
  simp only [← mul_sum]
  refine h.trans_eq ?_
  simp only [pathLoss, Law.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Absorb the three coefficients in the power used in the marked charge. -/
theorem linearize {d h f L : ℝ} (hd : d ≤ L ^ 10) (hh : h ≤ L ^ 10) (hf : f ≤ L ^ 10) :
    d * μ.avg (b.P.d b.P.x) + h * b.H μ + f * b.binsCost μ ≤ μ.avg (b.charge L) := by
  have hF (a) : 0 ≤ b.F a := sum_nonneg fun j _ ↦ (b.lev j).F_nn a
  have hD := μ.nn_avg (b.P.nonneg b.P.x)
  have hH : 0 ≤ b.H μ := sum_nonneg fun e _ ↦ mul_nonneg (b.P.radius e)
    (binEntropy_nonneg (b.u_mem μ e).1 (b.u_mem μ e).2)
  have hB : 0 ≤ b.binsCost μ := by
    refine sum_nonneg fun a _ ↦ mul_nonneg (hF a) ?_
    have hp := μ.unit b.bins (some a)
    exact add_nonneg hp.1 (negMulLog_nonneg hp.1 hp.2)
  have hmark : b.binsCost μ ≤ (∑ a, b.ξ a * b.F a) +
      μ.avg (fun y ↦ binLoss b.F b.ξ (b.bins y)) :=
    bin_tangent μ b.bins b.F b.ξ hF (fun a ↦ (xi_mem (b.scale a) b.positive).1)
  unfold charge
  rw [μ.scale, μ.add, μ.add, μ.add, μ.scale, μ.const]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd hD)
    (mul_le_mul_of_nonneg_right hh hH)) (mul_le_mul_of_nonneg_right hf hB)).trans ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [b.H_le μ, hmark]) (by positivity)

end Row
end OnlineMetricMatching.PathAllocation.RowCharge
