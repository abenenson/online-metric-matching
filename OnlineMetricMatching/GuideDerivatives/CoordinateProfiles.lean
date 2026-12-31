module

public import OnlineMetricMatching.GuideDerivatives.CoordinateLaw
public import OnlineMetricMatching.Prices.NodePrices
public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace

/-!
# Orientation and replacement of price coins

Replacing one coordinate by an independent sample preserves the product measure. The
coordinate tests use the density and the oriented hinge profile to evaluate the price
and its slope along that coordinate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides.Joint
open Finset Function Real MeasureTheory Filter
open scoped Classical Topology
open Tree.Plan

lemma replace {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ ↦ update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t := update s i Set.univ
  have he : (fun p : (ι → ℝ) × ℝ ↦ update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi t ×ˢ s i := by
    ext ⟨ω,z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj, t]
      simpa [t, update_of_ne hj] using h j
    · rintro ⟨h,hz⟩ j
      by_cases hj : j = i
      · subst j; simpa using hz
      simpa [t, update_of_ne hj] using h j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    Measure.pi_pi]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j ↦ μ j (s j))
    (mem_univ i)]
  simp only [t, update_self, measure_univ, mul_one]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]

def turn (rev : Bool) (z : ℝ) := if rev then 1-z else z

def sign (rev : Bool) : ℝ := if rev then -1 else 1

structure Spec (μ : Measure ℝ) (rev : Bool) (ρ : ℝ → ℝ) (b : ℝ) where
  ν : Measure ℝ
  prob : IsProbabilityMeasure ν
  mp : MeasurePreserving (turn rev) ν μ
  law : ∀ g : ℝ → ℝ, (∫ z, g z ∂ν) = ∫ z in (0:ℝ)..1, g z * ρ z
  ac : AbsolutelyContinuousOnInterval ρ 0 1
  nn : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ ρ z
  rate : ∀ z ∈ Set.Icc (0:ℝ) 1, |deriv ρ z| ≤ b * ρ z

def decreasing {b : ℝ} (hb : 0 < b) : Spec (Tree.coin b) false (Tree.density b) b where
  ν := Tree.coin b
  prob := Tree.coin_probability hb
  mp := MeasurePreserving.id _
  law := Tree.coin_integral hb
  ac := (Tree.density_smooth b).contDiffOn.absolutelyContinuousOnInterval
  nn z _ := (Tree.density_positive hb z).le
  rate z _ := by
    rw [(Tree.density_deriv _ _).deriv, abs_mul, abs_neg, abs_of_pos hb,
      abs_of_pos (Tree.density_positive hb z)]

def orient (rev : Bool) (p : Axis.Profile) : Axis.Profile :=
  if rev then ⟨p.offset + p.linear + p.bend * (1-p.knot), -p.linear - p.bend,
    p.bend, 1-p.knot⟩ else p

lemma clip_turn (z : ℝ) : clamp (1-z) = 1 - clamp z := by
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma orient_val (rev : Bool) (p : Axis.Profile) (z : ℝ) :
    (orient rev p).val z = p.val (turn rev z) := by
  cases rev
  · rfl
  simp only [orient, turn, ↓reduceIte, Axis.Profile.val,
    show Axis.Profile.clip = clamp from rfl, clip_turn]
  rw [show max 0 (1 - clamp z - p.knot) =
    (1 - clamp z - p.knot) + max 0 (clamp z - (1 - p.knot)) by
      simp only [max_def]; split_ifs <;> linarith]
  ring

lemma orient_slope (rev : Bool) (p : Axis.Profile) (z : ℝ)
    (hz : z ≠ (orient rev p).knot) :
    sign rev * p.slope (turn rev z) = (orient rev p).slope z := by
  cases rev
  · simp [orient, sign, turn]
  simp only [orient, sign, turn, ↓reduceIte, Axis.Profile.slope] at *
  split_ifs <;> first | ring1 | exfalso; apply hz; linarith

end OnlineMetricMatching.Guides.Joint
