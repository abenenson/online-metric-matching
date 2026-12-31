module

public import OnlineMetricMatching.Prices.RandomOrder
public import OnlineMetricMatching.Prices.IndependentCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Prices at one node

Depth indices start at zero, so index d denotes distance d+1 down the tree.
Clipping outside the unit cube only extends the observables off the support. The crossing
estimate reads the incremental price along one coordinate of this cube.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function MeasureTheory
open scoped Classical NNReal

def tilt (d : ℕ) : ℝ := 1 / ((d : ℝ) + 2) ^ 2

theorem tilt_pos (d : ℕ) : 0 < tilt d := by unfold tilt; positivity

theorem sum_tilt (m : ℕ) : ∑ d : Fin m, tilt d.val ≤ 1 := by
  suffices ∑ d : Fin m, tilt d.val ≤ 1 - 1 / (m + 1 : ℝ) by
    exact this.trans (sub_le_self _ (by positivity))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ht : tilt m ≤ 1 / ((m : ℝ) + 1) - 1 / (m + 1 + 1 : ℝ) := by
      unfold tilt
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      field_simp
      linarith
    linarith

/-- Private random coordinates, one for each descendant at each depth. -/
structure Plan (S : Type) (m : ℕ) where
  count : Fin m → ℕ
  pos : ∀ d, 1 ≤ count d
  tag : ∀ d, S → Fin (count d)

namespace Plan
variable {S : Type} {m : ℕ} (P : Plan S m)

abbrev Axis := Σ d, Fin (P.count d)
abbrev Cube := P.Axis → ℝ

def addr (d : Fin m) (s : S) : P.Axis := ⟨d, P.tag d s⟩

def clamp (x : ℝ) := max 0 (min 1 x)

theorem clamp_eq {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : clamp x = x := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]

def price (z : P.Cube) (s : S) := -∑ d, tilt d.val * clamp (z (P.addr d s))

theorem measurable_price (s : S) : Measurable (fun z ↦ P.price z s) := by
  unfold price clamp
  fun_prop

theorem price_range (z : P.Cube) (s : S) : P.price z s ∈ Set.Icc (-1 : ℝ) 0 := by
  unfold price
  constructor
  · apply neg_le_neg
    refine le_trans (sum_le_sum fun d _ ↦ ?_) (sum_tilt m)
    exact mul_le_of_le_one_right (tilt_pos _).le
      (max_le zero_le_one (min_le_left _ _))
  · exact neg_nonpos.mpr (sum_nonneg fun _ _ ↦ mul_nonneg (tilt_pos _).le (le_max_left _ _))

def law (i : P.Axis) := coin (rate (P.count i.1))

instance (i : P.Axis) : IsProbabilityMeasure (P.law i) :=
  coin_probability (rate_pos (P.pos i.1))

def line (z : P.Cube) (i : P.Axis) (t : ℝ) (s : S) :=
  -∑ d, tilt d.val * (if P.addr d s = i then t else clamp (z (P.addr d s)))

def slope (i : P.Axis) (s : S) :=
  if P.addr i.1 s = i then -tilt i.1.val else 0

theorem line_eq (z : P.Cube) (i : P.Axis) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.line z i t = P.price (update z i t) := by
  funext s
  unfold line price
  congr 1
  apply sum_congr rfl
  intro d _
  by_cases h : P.addr d s = i
  · rw [ite_eq_left h, h, update_self, clamp_eq ht]
  rw [ite_eq_right h, update_of_ne h]

theorem line_deriv (z : P.Cube) (i : P.Axis) (t : ℝ) (s : S) :
    HasDerivAt (fun u ↦ P.line z i u s) (P.slope i s) t := by
  let b := fun d : Fin m ↦ if P.addr d s = i then tilt d.val else 0
  have hd (d : Fin m) : HasDerivAt
      (fun u ↦ tilt d.val * (if P.addr d s = i then u else clamp (z (P.addr d s)))) (b d) t := by
    by_cases h : P.addr d s = i
    · simpa [h, b] using (hasDerivAt_id' t).const_mul (tilt d.val)
    · simp only [b, ite_eq_right h]; exact hasDerivAt_const _ _
  have he : -(∑ d, b d) = P.slope i s := by
    rw [sum_eq_single i.1]
    · unfold b slope; split <;> simp
    · intro d _ hn
      exact ite_eq_right (fun h ↦ hn (congrArg Sigma.fst h))
    · simp
  rw [← he]
  exact (HasDerivAt.fun_sum (A := fun d u ↦ tilt d.val *
    (if P.addr d s = i then u else clamp (z (P.addr d s)))) (fun d _ ↦ hd d)).neg

theorem line_lipschitz (z : P.Cube) (i : P.Axis) (s : S) :
    LipschitzWith (Real.toNNReal (tilt i.1.val)) (fun u ↦ P.line z i u s) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (P.line_deriv z i t s).differentiableAt)
  intro t
  rw [(P.line_deriv z i t s).deriv]
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (tilt_pos _).le, coe_nnNorm, Real.norm_eq_abs, slope]
  split
  · rw [abs_neg, abs_of_pos (tilt_pos _)]
  · rw [abs_zero]; exact (tilt_pos _).le

end Plan
end OnlineMetricMatching.Tree
