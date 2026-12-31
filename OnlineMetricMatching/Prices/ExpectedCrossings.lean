module

public import OnlineMetricMatching.Prices.NodePrices
public import OnlineMetricMatching.DistanceReduction.IndependentLotteries

/-!
# Expected crossings at a single depth

An arrival fixes the differentiated coordinate before drawing the private order.
After integrating, add the other nonnegative face terms to make the bound
independent of which child copy arrived. The node budget sums this estimate over depths.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree.Plan
open Finset Function MeasureTheory
open scoped Classical

variable {S : Type} [Fintype S] {m : ℕ} (P : Plan S m)

def cross (d : Fin m) (s i : S) : ℝ := if P.addr d i = P.addr d s then 0 else 1

def lottery := orderLaw P.measurable_price (Measure.pi P.law)

variable (a : Arrival S) (d : Fin m)

theorem crossing_slope (z : P.Cube) :
    let i := P.addr d a.s
    ∀ᵐ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      deriv (fun u ↦ a.inc (P.line z i u)) t =
        tilt d.val * P.cross d a.s (a.out (P.line z i t)) := by
  let i := P.addr d a.s
  filter_upwards [a.slope (P.line_lipschitz z i) (P.line_deriv z i)] with t h ht
  rw [h ht]
  change (if P.addr d (a.out (P.line z i t)) = i then -tilt d.val else 0) -
    (if i = i then -tilt d.val else 0) = _
  unfold cross
  dsimp only [i]
  split <;> simp

theorem inc_obs : Observable (fun z ↦ a.inc (P.price z)) 1 := by
  refine ⟨measurable_inc P.measurable_price a, fun _ ↦ a.inc_nonneg _, fun z ↦ ?_⟩
  rw [Arrival.inc_eq]
  linarith [(P.price_range z (a.out (P.price z))).2, (P.price_range z a.s).1]

theorem cross_obs : Observable (fun z ↦ P.cross d a.s (a.out (P.price z))) 1 := by
  refine ⟨measurable_out P.measurable_price a (P.cross d a.s), ?_, ?_⟩ <;>
    intro z <;> unfold cross <;> split <;> norm_num

theorem line_bound (z : P.Cube) :
    let i := P.addr d a.s
    (∫ t, tilt d.val * P.cross d a.s (a.out (P.price (update z i t))) ∂P.law i) ≤
      rate (P.count d) * (∫ t, a.inc (P.price (update z i t)) ∂P.law i) +
        density (rate (P.count d)) 1 * a.inc (P.price (update z i 1)) := by
  let i := P.addr d a.s
  have hp := rate_pos (P.pos d)
  have he (g : (S → ℝ) → ℝ) :
      (∫ t, g (P.price (update z i t)) ∂P.law i) =
        ∫ t, g (P.line z i t) ∂coin (rate (P.count d)) := by
    change (∫ t, g (P.price (update z i t)) ∂coin (rate (P.count d))) = _
    rw [coin_integral hp, coin_integral hp]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [P.line_eq z i ht]
  have ht := coin_bound hp (a.continuous_inc (P.line_lipschitz z i))
    (fun _ _ ↦ a.inc_nonneg _) (P.crossing_slope a d z)
  rw [P.line_eq z i (Set.right_mem_Icc.mpr zero_le_one)] at ht
  dsimp only
  rw [he (fun p ↦ tilt d.val * P.cross d a.s (a.out p)), he a.inc]
  exact ht

def face (d : Fin m) (c : Fin (P.count d)) (z : P.Cube) : P.Cube :=
  update z ⟨d, c⟩ 1

def increment (a : Arrival S) (u : P.Cube → P.Cube) :=
  ∫ z, a.inc (P.price (u z)) ∂Measure.pi P.law

theorem crossing :
    tilt d.val * P.lottery.mean (fun p ↦ P.cross d a.s (a.out p)) ≤
      rate (P.count d) * P.increment a id +
        density (rate (P.count d)) 1 * ∑ c, P.increment a (P.face d c) := by
  rw [lottery, mean_orderLaw _ _ _ (fun p q h ↦ by rw [same_out a h]), ← integral_const_mul]
  have hp := rate_pos (P.pos d)
  have hd := (density_positive hp 1).le
  apply (coordinate_bound P.law (P.addr d a.s)
    ((P.cross_obs a d).scale (tilt_pos _).le) (P.inc_obs a) hp.le hd (P.line_bound a d)).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hd
  exact single_le_sum (f := fun c ↦ P.increment a (P.face d c))
    (fun _ _ ↦ integral_nonneg fun _ ↦ a.inc_nonneg _) (mem_univ (P.tag d a.s))

end OnlineMetricMatching.Tree.Plan
