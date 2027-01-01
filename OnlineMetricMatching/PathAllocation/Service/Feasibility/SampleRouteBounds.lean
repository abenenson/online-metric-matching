module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.SampleRouteBoundsSize
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.FlowCoordinatesRepair
import Mathlib.Tactic.GCongr

/-!
# Uniform bounds for sampled flow coordinates

`weight_inv` uses the largest radius or level in the table, regardless of
which offers are feasible. `step_le` bounds even unused step indices by
height. Thus `flow_bounds_of_edges` is independent of the count laws.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRouteBounds

open Finset SampleParameters SampleTree
open SampleMenu (O B lo)
open scoped Classical

variable {k : ℕ}

private theorem inv_quote {a b : ℝ} (p : Prop) {n : ℕ} (i : Fin (n+1)) (d : ℝ)
    (hu : 1 ≤ u k) (ha : 1 ≤ a) (hb : 0 < b) (hb' : b ≤ u k)
    (hw : 0 < (SampleMenu.quoteAt i (min 1 (a/b)) d p).1) :
    (SampleMenu.quoteAt i (min 1 (a/b)) d p).1⁻¹ ≤ u k := by
  unfold SampleMenu.quoteAt at *
  split at hw
  · rename_i he
    rw [ite_eq_left he]
    exact (inv_le_comm₀ hw (zero_lt_one.trans_le hu)).mpr
      (le_min (inv_le_one_of_one_le₀ hu) ((inv_anti₀ hb hb').trans
        (by rw [← one_div]; exact div_le_div_of_nonneg_right ha hb.le)))
  · exact (lt_irrefl _ hw).elim

private theorem lo_one (a : B k) : 1 ≤ lo a :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

section
variable (h : Bounds k)
include h

private theorem radius_le (a : B k) : lo a ≤ u k := by
  have ha : a.val ≤ top k := Nat.le_of_lt_succ (mem_range.mp a.property)
  calc
    lo a ≤ (2 : ℝ)^top k := pow_le_pow_right₀ (by norm_num) ha
    _ ≤ 32 * (k : ℝ)^12 := by exact_mod_cast h.scales.radii
    _ ≤ (k + 1 : ℝ)^13 := by rw [pow_succ' _ 12]; gcongr <;> linarith [base_large h]
    _ ≤ u k := pow_le_u (by decide)

private theorem height_power : (4 : ℝ)^(topLevel k + 1) ≤ (k+1 : ℝ)^3 := by
  have ht : (4 : ℝ)^topLevel k ≤ 8 * (k : ℝ)^2 := by exact_mod_cast h.scales.levels
  calc
    _ ≤ 32 * (k : ℝ)^2 := by rw [pow_succ]; linarith
    _ ≤ _ := by rw [pow_succ' _ 2]; gcongr <;> linarith [base_large h]

private theorem local_inv {X : Type} [Fintype X] [MetricSpace X]
    (D : SiteMetric X) (w : Tape X (topLevel k+1)) (x : X) (i : Fin (topLevel k+1))
    (o : SampleMenu.Local (topLevel k) k)
    (hw : 0 < SampleMenu.localWeight D w k (depth k) x i o) :
    (SampleMenu.localWeight D w k (depth k) x i o)⁻¹ ≤ u k := by
  have hu : 1 ≤ u k := by linarith [constant_le h]
  rcases o with _ | ⟨a,j,_|b⟩
  · exact (show (1:ℝ)⁻¹ ≤ u k by simpa using hu)
  · have hj : OfferBudget.level j ≤ u k :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) j.isLt.le).trans
        ((height_power h).trans (pow_le_u (by decide)))
    exact inv_quote _ i _ hu (by linarith [lo_one a] : 1 ≤ 512 * lo a)
      (OfferBudget.level_pos j) hj hw
  · exact inv_quote _ i _ hu (by linarith [lo_one a] : 1 ≤ 4 * lo a)
      (SampleMenu.lo_pos b) (radius_le h b) hw

private theorem log_le {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hi : x⁻¹ ≤ u k) :
    |Real.log (2*x)| ≤ u k := by
  have hp : 0 < 2*x := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hs : (2*x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp, constant_le h]⟩

private theorem discount_le (j : ℕ) : |8 * beta k * rho k ^ j| ≤ u k := by
  have hb : beta k ≤ 1 := by
    have ht : 1 ≤ (L k : ℝ)^5 := one_le_pow₀ (by linarith [h.large])
    exact div_le_one_of_le₀ ht (by linarith)
  have hn := h.lift.beta
  have hr := h.lift.rho
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le h.unit)).trans
    (by linarith [constant_le h])

private theorem coeff_le {j : ℕ} (hj : j ≤ topLevel k + 1) :
    liftCoeff (delta k) j ≤ (k+1 : ℝ)^3 := by
  have hd : 0 < 1 - delta k := by linarith [delta_le k]
  have hr : (1 + delta k) / (1 - delta k) ≤ 4 := by
    rw [div_le_iff₀ hd]
    linarith [delta_le k]
  have := delta_pos k
  exact (pow_le_pow_left₀ (by positivity) hr _).trans
    ((pow_le_pow_right₀ (by norm_num) hj).trans (height_power h))
end

variable {X R : Type} [Fintype X] [MetricSpace X] (D : SiteMetric X)
  (w : Tape X (topLevel k+1)) (xs : R → X) (μ : R → RowCharge.Law X) (S : Finset X)

/-- The common row table, with no consistency conditions on its laws. -/
abbrev state := (H D w).state (depth k) (SampleMenu.treeOffers D w k (depth k) xs μ) S

/-- Every weight, including the zero entries at the root. -/
theorem weight_mem (v : (H D w).Vertex) (o : O R (topLevel k) k) :
    ((state D w xs μ S).routes v).weight o ∈ Set.Icc (0:ℝ) 1 := by
  change (SampleMenu.treeOffers D w k (depth k) xs μ).weight v o ∈ _
  by_cases hv : (H D w).ht v < topLevel k+1
  · rw [SampleMenu.tree_weight D w k (depth k) xs v hv]
    exact (SampleMenu.local_bounds D w k (depth k) (xs o.1) ⟨_,hv⟩ o.2).1
  · simp only [SampleMenu.treeOffers, SampleMenu.treeOffersBy, hv, ↓reduceDIte]
    exact ⟨le_rfl, zero_le_one⟩

variable (h : Bounds k)
include h

/-- A positive weight cannot be smaller than the reciprocal of the common bound. -/
theorem weight_inv (v : (H D w).Vertex) (o : O R (topLevel k) k)
    (hw : 0 < ((state D w xs μ S).routes v).weight o) :
    (((state D w xs μ S).routes v).weight o)⁻¹ ≤ u k := by
  change 0 < (SampleMenu.treeOffers D w k (depth k) xs μ).weight v o at hw
  change ((SampleMenu.treeOffers D w k (depth k) xs μ).weight v o)⁻¹ ≤ _
  by_cases hv : (H D w).ht v < topLevel k+1
  · rw [SampleMenu.tree_weight D w k (depth k) xs v hv] at hw ⊢
    exact local_inv h D w (xs o.1) ⟨_,hv⟩ o.2 hw
  · simp only [SampleMenu.treeOffers, SampleMenu.treeOffersBy, hv, ↓reduceDIte] at hw
    exact (lt_irrefl _ hw).elim

/-- All padded indices, including the formal root edge and every direct jump. -/
theorem step_le (v : (H D w).Vertex) (hv : (H D w).ht v < topLevel k + 1)
    (i : (H D w).Vertex ⊕ X) :
    let r := (state D w xs μ S).routes v
    |liftCoeff (delta k) (r.level i) * r.len i| ≤ u k := by
  intro r
  have hl : r.level i ≤ topLevel k + 1 := by
    cases i with
    | inl t => exact (Nat.sub_le _ _).trans hv.le
    | inr x => exact Nat.succ_le_succ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ hv))
  have hn (t : (H D w).Vertex) : (H D w).len t ∈ Set.Ioc 0 ((k + 1 : ℝ)^3) :=
    ⟨(H D w).len_pos t, (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      ((H D w).present t).1).trans (height_power h)⟩
  have hi : r.len i ∈ Set.Ioc 0 ((k + 1 : ℝ)^3) := by
    cases i with
    | inl t => exact hn t
    | inr x => exact hn ((H D w).terminal (depth k) v x)
  have hc := liftCoeff_pos (delta_pos k) (by linarith [delta_le k]) (r.level i)
  rw [abs_of_pos (mul_pos hc hi.1)]
  refine (mul_le_mul (coeff_le h hl) hi.2 hi.1.le (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_u (by decide)

variable [Nonempty X]

/-- Only edge membership is used, so overwriting all tails and the mass is harmless. -/
theorem flow_bounds_of_edges {m : ℕ} (T : LiftTree (H D w).Vertex (Fin m))
    (he : T.edges = (SampleLift.base D w m).edges) :
    FlowCoordinates.Bounds T (state D w xs μ S) (beta k) (delta k) (rho k) (u k) where
  one := by linarith [constant_le h]
  delta := delta_pos k
  small := by linarith [delta_le k]
  inv := delta_inv h
  weight v _ o := by linarith [(weight_mem D w xs μ S v o).2, constant_le h]
  log v _ o hw := log_le h hw (weight_mem D w xs μ S v o).2 (weight_inv D w xs μ S h v o hw)
  discount v _ := discount_le h _
  step v hv i := step_le D w xs μ S h v ((H D w).mem_edges.mp (he ▸ hv)) i

/-- The sampled base tree with arbitrary count index size. -/
theorem flow_bounds (m : ℕ) :
    FlowCoordinates.Bounds (SampleLift.base D w m) (state D w xs μ S)
      (beta k) (delta k) (rho k) (u k) :=
  flow_bounds_of_edges D w xs μ S h _ rfl

end OnlineMetricMatching.PathAllocation.SampleRouteBounds
