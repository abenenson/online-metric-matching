module

public import OnlineMetricMatching.GuideDerivatives.CoordinateProfiles

/-!
# Turning a one-coordinate profile into an integration test

The shape and measurability of a price profile give a valid derivative test for a single
coin. The competition estimate applies this test when the coin lies in the interval on
which its center wins.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides.Joint
open Finset Function Real MeasureTheory Filter
open scoped Classical Topology
open Scales (ind)

variable {ι X : Type} [DecidableEq ι] {i : ι} {rev : Bool} {b cap : ℝ} {ρ : ℝ → ℝ}
  {θ v : (ι → ℝ) → X → ℝ} {mask : X → (ι → ℝ) → Prop} {lo : X → (ι → ℝ) → ℝ}
  {coeff : X → ℝ}

def probe (i : ι) (rev : Bool) (ρ : ℝ → ℝ) (b : ℝ)
    (mask : X → (ι → ℝ) → Prop) (lo : X → (ι → ℝ) → ℝ) (coeff : X → ℝ)
    (cap : ℝ) (v : (ι → ℝ) → X → ℝ) : Axis (ι → ℝ) X where
  line ω z := update ω i (turn rev z)
  density := ρ
  rate := b
  mask x ω := ind (mask x ω)
  lower := lo
  coeff := coeff
  cap := cap
  slope ω y := sign rev * v ω y

def Shape (i : ι) (θ v : (ι → ℝ) → X → ℝ) :=
  ∀ ω y, ∃ p : Axis.Profile,
    (∀ z, θ (update ω i z) y = p.val z) ∧
      ∀ z ∈ Set.Ioo (0:ℝ) 1, z ≠ p.knot → v (update ω i z) y = p.slope z

def lines (h : Shape i θ v) : (probe i rev ρ b mask lo coeff cap v).Lines θ where
  profile ω y := orient rev (h ω y).choose
  value ω y z := ((h ω y).choose_spec.1 _).trans (orient_val ..).symm
  slope ω y z hz he := by
    let p := (h ω y).choose
    change z ≠ (orient rev p).knot at he
    have ht : turn rev z ∈ Set.Ioo (0:ℝ) 1 ∧ turn rev z ≠ p.knot := by
      rcases hz with ⟨h₁,h₂⟩
      cases rev
      · exact ⟨⟨h₁,h₂⟩,he⟩
      simp only [turn, orient, ↓reduceIte] at *
      exact ⟨⟨by linarith,by linarith⟩,fun h ↦ he (by linarith)⟩
    exact (congrArg (sign rev * ·) ((h ω y).choose_spec.2 _ ht.1 ht.2)).trans
      (orient_slope rev p _ he)

omit [DecidableEq ι] in
def Regular (v : (ι → ℝ) → X → ℝ) :=
  ∀ y, Measurable (fun ω ↦ v ω y) ∧ ∃ M, ∀ ω, |v ω y| ≤ M

def Upper (i : ι) (rev : Bool) (mask : X → (ι → ℝ) → Prop)
    (lo : X → (ι → ℝ) → ℝ) :=
  ∀ x ω, ∀ᵐ z : ℝ, z ∈ Set.Ioo (0:ℝ) 1 →
    (mask x (update ω i (turn rev z)) ↔ lo x ω < z)

variable [Fintype ι] {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

def draw (d : Spec (μ i) rev ρ b) (h : Shape i θ v) (hm : Regular v)
    (he : ∀ x, MeasurableSet {ω | mask x ω}) (hu : Upper i rev mask lo)
    (hl : ∀ x ω, lo x ω ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x, coeff x ∈ Set.Icc 0 cap) (hn : 0 ≤ cap) :
    (probe i rev ρ b mask lo coeff cap v).Draw (Measure.pi μ) θ where
  law := d.ν
  probability := d.prob
  independent := {
    replace := by
      have := d.prob
      exact (replace μ i).comp ((MeasurePreserving.id _).prod d.mp)
    law := d.law
    event := fun x ↦ ⟨_,he x,fun ω ↦ by simp [probe, ind, Set.indicator]⟩
    upper := by
      intro x ω
      filter_upwards [hu x ω,volume.ae_ne 1] with z hz hz' hs
      simp only [probe, Set.indicator, ind, Set.mem_Ioc, and_iff_left hs.2,
        hz ⟨hs.1,lt_of_le_of_ne hs.2 hz'⟩] }
  lines := lines h
  density_ac := d.ac
  density_nn := d.nn
  rate := d.rate
  lower := hl
  coeff := hc
  cap := hn
  face := by
    change Measurable (fun ω : ι → ℝ ↦ update ω i (turn rev 1))
    exact measurable_update_left
  slopes y := by
    obtain ⟨hv,M,hM⟩ := hm y
    apply Integrable.of_bound (hv.const_mul (sign rev)).aestronglyMeasurable M
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, show |sign rev| = 1 by cases rev <;> simp [sign], one_mul]
      exact hM ω

end OnlineMetricMatching.Guides.Joint
