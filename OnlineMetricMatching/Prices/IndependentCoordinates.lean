module

public import OnlineMetricMatching.Prices.ExponentialDensity
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Lifting a one-coordinate crossing estimate to independent prices

The product comparison uses Tonelli for nonnegative functions. All real-valued
observables here are bounded, including their restrictions to faces. This gives the integral
comparison used to count crossings at a node.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open MeasureTheory Function Filter
variable {ι : Type} [DecidableEq ι] [Fintype ι]

structure Observable {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (M : ℝ) : Prop where
  meas : Measurable f
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ M

namespace Observable
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f g : Ω → ℝ} {M N : ℝ}

theorem integrable (hf : Observable f M) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.meas.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf.lo _)]; exact hf.hi _)

theorem comp (hf : Observable f M) {u : Ω' → Ω} (hu : Measurable u) :
    Observable (fun x ↦ f (u x)) M :=
  ⟨hf.meas.comp hu, fun _ ↦ hf.lo _, fun _ ↦ hf.hi _⟩

theorem scale (hf : Observable f M) {b : ℝ} (hb : 0 ≤ b) :
    Observable (fun x ↦ b * f x) (b * M) :=
  ⟨hf.meas.const_mul _, fun _ ↦ mul_nonneg hb (hf.lo _),
    fun _ ↦ mul_le_mul_of_nonneg_left (hf.hi _) hb⟩

theorem add (hf : Observable f M) (hg : Observable g N) : Observable (fun x ↦ f x + g x) (M + N) :=
  ⟨hf.meas.add hg.meas, fun _ ↦ add_nonneg (hf.lo _) (hg.lo _),
    fun _ ↦ add_le_add (hf.hi _) (hg.hi _)⟩

theorem convert_integral (hf : Observable f M) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (hf.integrable μ) (ae_of_all _ hf.lo)

end Observable

variable (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  {f g : (ι → ℝ) → ℝ} {M N : ℝ}

theorem coordinate_le (i : ι) (hf : Observable f M) (hg : Observable g N)
    (hl : ∀ z, ∫ x, f (update z i x) ∂μ i ≤ ∫ x, g (update z i x) ∂μ i) :
    ∫ z, f z ∂Measure.pi μ ≤ ∫ z, g z ∂Measure.pi μ := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg.lo)).mp
  rw [hf.convert_integral, hg.convert_integral]
  apply lintegral_le_of_lmarginal_le {i} hf.meas.ennreal_ofReal hg.meas.ennreal_ofReal
  rw [lmarginal_singleton, lmarginal_singleton]
  intro z
  dsimp only
  have h : Measurable (update z i) := measurable_update z
  rw [← (hf.comp h).convert_integral, ← (hg.comp h).convert_integral]
  exact ENNReal.ofReal_le_ofReal (hl z)

/-- Integrate the inequality on a coin line, retaining the face charge. -/
theorem coordinate_bound (i : ι) (hf : Observable f M) (hg : Observable g N)
    {B r : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hl : ∀ z, ∫ x, f (update z i x) ∂μ i ≤
      B * (∫ x, g (update z i x) ∂μ i) + r * g (update z i 1)) :
    ∫ z, f z ∂Measure.pi μ ≤ B * (∫ z, g z ∂Measure.pi μ) +
      r * ∫ z, g (update z i 1) ∂Measure.pi μ := by
  have hm : Measurable (fun z : ι → ℝ ↦ update z i 1) := measurable_update_left
  have ht := (hg.scale hb).add ((hg.comp hm).scale hr)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hg.scale hb).integrable _) (((hg.comp hm).scale hr).integrable _)]
  apply coordinate_le μ i hf ht
  intro z
  simp only [update_idem]
  rw [integral_add ((hg.comp (measurable_update z)).scale hb |>.integrable _)
    (integrable_const _), integral_const_mul, integral_const]
  simpa using hl z

end OnlineMetricMatching.Tree
