module

public import OnlineMetricMatching.Guides.OrientedIntegration
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resampling an oriented guide coordinate

Replacing a coin by an independent draw preserves the joint law. Fubini
then gives the masked integral when a test wins on one upper interval.
Endpoint conventions and any ties on null sets can be ignored. The line profiles use this
identity to convert pointwise derivatives into integral bounds.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides.Axis
open MeasureTheory Filter Set

variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Axis Ω X}

/-- An independent coordinate with a given density and upper winning intervals. -/
structure Independent (a : Axis Ω X) (μ : Measure Ω) (ν : Measure ℝ) : Prop where
  replace : MeasurePreserving (Function.uncurry a.line) (μ.prod ν) μ
  law : ∀ g : ℝ → ℝ, (∫ z, g z ∂ν) = ∫ z in (0 : ℝ)..1, g z * a.density z
  event : ∀ x, ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, a.mask x ω = E.indicator (fun _ ↦ 1) ω
  upper : ∀ x ω, ∀ᵐ z : ℝ, z ∈ Ioc (0 : ℝ) 1 →
    a.mask x (a.line ω z) = (Ioc (a.lower x ω) 1).indicator (fun _ ↦ 1) z

variable {ν : Measure ℝ}

theorem Independent.inner_eq (h : a.Independent μ ν) (x : X) (F : Ω → ℝ) (ω : Ω)
    (hl : a.lower x ω ∈ Icc (0 : ℝ) 1) :
    (∫ z, a.mask x (a.line ω z) * F (a.line ω z) ∂ν) = a.inner x F ω := by
  let E := Ioc (a.lower x ω) 1
  have hs : E ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left hl.1
  rw [h.law, inner]
  calc
    _ = ∫ z in (0 : ℝ)..1, E.indicator (fun t ↦ F (a.line ω t) * a.density t) z := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [h.upper x ω] with z hz hm
      rw [uIoc_of_le zero_le_one] at hm
      rw [hz hm]
      by_cases he : z ∈ E
      · rw [indicator_of_mem he, indicator_of_mem he, one_mul]
      · rw [indicator_of_notMem he, indicator_of_notMem he, zero_mul, zero_mul]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hl.2,
        setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs]

theorem Independent.resample [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : a.Independent μ ν) (hl : ∀ x ω, a.lower x ω ∈ Icc (0 : ℝ) 1)
    (x : X) (F : Ω → ℝ) (hf : Integrable F μ) :
    Integrable (fun ω ↦ a.mask x ω * F ω) μ ∧ Integrable (a.inner x F) μ ∧
    (∫ ω, a.mask x ω * F ω ∂μ) = ∫ ω, a.inner x F ω ∂μ := by
  let g := fun ω ↦ a.mask x ω * F ω
  have hg : Integrable g μ := by
    obtain ⟨E, he, hm⟩ := h.event x
    have heq : g = E.indicator F := by
      ext ω
      unfold g
      rw [hm]
      by_cases ho : ω ∈ E <;> simp [ho]
    exact heq.symm ▸ hf.indicator he
  let u := Function.uncurry a.line
  have hi := h.replace.integrable_comp_of_integrable hg
  have he : (fun ω ↦ ∫ z, g (u (ω, z)) ∂ν) = a.inner x F :=
    funext fun ω ↦ h.inner_eq x F ω (hl x ω)
  refine ⟨hg, he ▸ hi.integral_prod_left, ?_⟩
  have hm : AEStronglyMeasurable g (Measure.map u (μ.prod ν)) := by
    rw [show Measure.map u (μ.prod ν) = μ from h.replace.map_eq]
    exact hg.aestronglyMeasurable
  have ht := integral_map h.replace.measurable.aemeasurable hm
  rw [h.replace.map_eq] at ht
  rw [← he]
  exact ht.trans (integral_prod _ hi)

end OnlineMetricMatching.Guides.Axis
