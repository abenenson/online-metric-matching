module

public import OnlineMetricMatching.GuideDerivatives.TotalFaces
public import OnlineMetricMatching.GuideCosts.AuxiliaryDistance
public import OnlineMetricMatching.SplitCompetition.MeasurableLabels

/-!
# One joint draw for every prefix and guide

A private coordinate is a guide paired with a level, or with no level
for the scalar stop. The color projection is shared. The entire product
has small total face mass and gives measurable prices for all guides.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}

variable {x y : X}

namespace Competition
abbrev Private (k : ℕ) := ↥(guides k) × Option ↥(Scales.levels k)
abbrev Sample (k : ℕ) (N : Nets X) := Draw k N (Private k)
variable {t : ↥(guides k)}


lemma private_card (hk : 1 ≤ k) : (Fintype.card (Private k) : ℝ) ≤ 100 * K k^2 := by
  have hp := K_pos k
  have hm : m k ^ 2 ≤ 2 * K k := by
    by_cases h : m k ≤ 4
    · nlinarith [m_pos k,K_ge k]
    nlinarith [(cube k).2,mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg (m k))]
  have hg : ((guides k).card : ℝ) ≤ 12 * K k := by linarith [guide_count hk]
  have hl : ((Scales.levels k).card : ℝ) + 1 ≤ 6 * K k := by
    simp only [Scales.levels,card_range,Nat.cast_add,Nat.cast_one]
    linarith [L_bound hk,K_ge k]
  simp only [Private,Fintype.card_prod,Fintype.card_option,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith [mul_le_mul hg hl (by positivity) (by positivity),sq_nonneg (K k)]

def coins (t : ↥(guides k)) (ω : Sample k N) : Coins where
  color := colors ω
  tilt j := if hj : j ∈ Scales.levels k then ω (.inr (t,some ⟨j,hj⟩)) else 0
  stop := ω (.inr (t,none))

def θ (u : ℝ) (σ : Offset k) (N : Nets X) (t : ↥(guides k)) (ω : Sample k N) :=
  price k u σ N t (coins t ω)

omit [MetricSpace X] [Fintype X] in
lemma color_meas (j : ℕ) (g : Key) (c : ℕ) :
    Measurable fun ω : Sample k N ↦ colors ω j g c :=
  by
    unfold colors
    split_ifs <;> first | exact measurable_const | exact measurable_pi_apply _

omit [MetricSpace X] [Fintype X] in
lemma tilt_meas (t : ↥(guides k)) (j : ℕ) :
    Measurable fun ω : Sample k N ↦ (coins t ω).tilt j := by
  simp only [coins]
  split_ifs
  · exact measurable_pi_apply _
  exact measurable_const

lemma θ_meas (u : ℝ) (σ : Offset k) (N : Nets X) (t : ↥(guides k)) (x : X) :
    Measurable fun ω ↦ θ u σ N t ω x := by
  unfold θ price
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro j _
    have hf := measurable_F (color_meas (k := k) (N := N)) k u σ N j x
    apply Measurable.const_mul
    apply Measurable.add (hf.const_mul _)
    apply Measurable.const_mul
    exact measurable_const.max (measurable_const.min (tilt_meas t j))
  exact Measurable.const_mul (measurable_const.max (measurable_const.min
    (measurable_pi_apply _))) _

lemma θ_lip (hk : Space k X) (hn : Valid k u σ N) (t : ↥(guides k)) (ω : Sample k N) :
    let f := θ u σ N t ω
    letI := Auxiliary.metric hk hn t
    LipschitzWith 1 f := Auxiliary.lipschitz hk hn _ _

end Competition

end OnlineMetricMatching.SegmentGuides
