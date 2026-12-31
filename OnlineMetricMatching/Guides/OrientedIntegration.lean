module

public import OnlineMetricMatching.Guides.IncrementDerivative

/-!
# Integrating guide increments on a coin axis

Orient a coordinate so its contributing side is an upper interval. A two-sided
threshold uses two orientations. The resampling identity is the product-law
property on this interval. It allows the winning interval to be empty up to a
null set, or to depend on all other coordinates. The price tests use this identity to integrate
each signed increment.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open MeasureTheory Filter Set
open scoped NNReal

variable {X S Ω : Type} [Fintype S] [MeasurableSpace Ω] {b : ℕ}

/-- Price data on one oriented coordinate. The coefficient and the contributing
interval may depend on the request site. The endpoint and density do not. -/
structure Axis (Ω X : Type) where
  line : Ω → ℝ → Ω
  density : ℝ → ℝ
  rate : ℝ
  mask : X → Ω → ℝ
  lower : X → Ω → ℝ
  coeff : X → ℝ
  cap : ℝ
  slope : Ω → X → ℝ

namespace Axis

variable (a : Axis Ω X) (μ : Measure Ω) (θ : Ω → X → ℝ)

def inner (x : X) (F : Ω → ℝ) (ω : Ω) :=
  ∫ z in a.lower x ω..1, F (a.line ω z) * a.density z

/-- Conditional integration and the oriented price derivative. -/
structure Valid : Prop where
  density_ac : AbsolutelyContinuousOnInterval a.density 0 1
  density_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ a.density z
  density_bound : ∀ z ∈ Icc (0 : ℝ) 1, |deriv a.density z| ≤ a.rate * a.density z
  lower_mem : ∀ x ω, a.lower x ω ∈ Icc (0 : ℝ) 1
  coeff_mem : ∀ x, a.coeff x ∈ Icc 0 a.cap
  cap_nn : 0 ≤ a.cap
  resample : ∀ x F, Integrable F μ →
    Integrable (fun ω ↦ a.mask x ω * F ω) μ ∧ Integrable (a.inner x F) μ ∧
    (∫ ω, a.mask x ω * F ω ∂μ) = ∫ ω, a.inner x F ω ∂μ
  regular : ∀ ω, ∃ L₀ : ℝ≥0, ∀ y, LipschitzWith L₀ (fun z ↦ θ (a.line ω z) y)
  partial_price : ∀ ω, ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 →
    ∀ y, HasDerivAt (fun u ↦ θ (a.line ω u) y) (a.slope (a.line ω z) y) z

def face (ω : Ω) := a.line ω 1

def tax := a.cap * a.density 1

def charge (x : X) (G : Ω → ℝ) (ω : Ω) := a.coeff x * (a.mask x ω * G ω)

def toll (x : X) (ω : Ω) := a.coeff x * (a.mask x ω * a.rate)

namespace Valid

variable {a μ θ} (ha : a.Valid μ θ)

include ha in
theorem tax_nn : 0 ≤ a.tax :=
  mul_nonneg ha.cap_nn (ha.density_nn 1 (right_mem_Icc.mpr zero_le_one))

include ha in
theorem charge_integrable (x : X) {F : Ω → ℝ} (hf : Integrable F μ) :
    Integrable (a.charge x F) μ := ((ha.resample x F hf).1).const_mul _

include ha in
theorem toll_integrable (x : X) {F : Ω → ℝ} (hf : Integrable F μ) :
    Integrable (fun ω ↦ a.toll x ω * F ω) μ := by
  simp only [toll, mul_assoc]
  exact ((ha.resample x _ (hf.const_mul a.rate)).1).const_mul _

include ha in
theorem integrate (x : X) {F D : Ω → ℝ}
    (hf : Integrable F μ) (hd : Integrable D μ)
    (he : Integrable (fun ω ↦ F (a.face ω)) μ) (hn : ∀ ω, 0 ≤ F ω)
    (hc : ∀ ω, AbsolutelyContinuousOnInterval (fun z ↦ F (a.line ω z)) 0 1)
    (hs : ∀ ω, ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 →
      deriv (fun u ↦ F (a.line ω u)) z = D (a.line ω z)) :
    (∫ ω, a.charge x D ω ∂μ) ≤ (∫ ω, a.toll x ω * F ω ∂μ) +
      a.tax * ∫ ω, F (a.face ω) ∂μ := by
  have hi (ω : Ω) : a.inner x D ω ≤ a.rate * a.inner x F ω + a.density 1 * F (a.face ω) := by
    have hl := ha.lower_mem x ω
    have hsub : Icc (a.lower x ω) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hl.1
    have hu : uIcc (a.lower x ω) 1 ⊆ uIcc (0 : ℝ) 1 := by
      rwa [uIcc_of_le hl.2, uIcc_of_le zero_le_one]
    refine le_trans (le_of_eq ?_) (upper_interval hl.2 ((hc ω).mono hu)
      (ha.density_ac.mono hu) (fun _ _ ↦ hn _) (fun z hz ↦ ha.density_nn z (hsub hz))
      (fun z hz ↦ ha.density_bound z (hsub hz)))
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hs ω] with z hz h
    rw [uIoc_of_le hl.2] at h
    rw [hz (hsub (Ioc_subset_Icc_self h))]
  obtain ⟨_, h₁, e₁⟩ := ha.resample x D hd
  obtain ⟨_, h₃, e₂⟩ := ha.resample x F hf
  have h := integral_mono h₁ ((h₃.const_mul a.rate).add (he.const_mul (a.density 1))) hi
  simp only [Pi.add_apply] at h
  rw [integral_add (h₃.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul,
    ← e₁, ← e₂] at h
  have et : (fun ω ↦ a.toll x ω * F ω) = fun ω ↦
      a.coeff x * (a.rate * (a.mask x ω * F ω)) := by ext; unfold toll; ring
  unfold charge
  rw [et, integral_const_mul, integral_const_mul, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h (ha.coeff_mem x).1).trans
  rw [mul_add, ← mul_assoc (a.coeff x) (a.density 1)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha.coeff_mem x).2
      (ha.density_nn 1 (right_mem_Icc.mpr zero_le_one))) (integral_nonneg fun ω ↦ hn _))

end Valid
end Axis

variable [MetricSpace X]

/-- Realized guide on a fixed input. Integrability is required also on faces. -/
structure GuideLaw (μ : Measure Ω) (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)
    (θ : Ω → X → ℝ) (G : Ω → Rule X S) : Prop where
  normalized : ∀ ω, LipschitzWith 1 (θ ω)
  guide : ∀ ω, Guide s (θ ω) (G ω)
  integrable : ∀ i, Integrable (fun ω ↦ progress s (θ ω) x hb i) μ

variable (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)
  (θ : Ω → X → ℝ) (G : Ω → Rule X S)

def inc (i : Fin b) (ω : Ω) := progress s (θ ω) x hb i
def diff (i : Fin b) (a : Axis Ω X) (ω : Ω) :=
  a.slope ω (s ((G ω).run x hb i)) - a.slope ω (x i)

variable {s x hb θ G} {μ : Measure Ω} {a : Axis Ω X}

theorem GuideLaw.integrate (h : GuideLaw μ s x hb θ G) (ha : a.Valid μ θ) (i : Fin b)
    (hd : Integrable (diff s x hb G i a) μ)
    (he : Integrable (fun ω ↦ inc s x hb θ i (a.face ω)) μ) :
    (∫ ω, a.charge (x i) (diff s x hb G i a) ω ∂μ) ≤
      (∫ ω, a.toll (x i) ω * inc s x hb θ i ω ∂μ) +
      a.tax * ∫ ω, inc s x hb θ i (a.face ω) ∂μ := by
  apply ha.integrate _ (h.integrable i) hd he (fun ω ↦ progress_nonneg s _ x hb (h.normalized ω) i)
  · intro ω
    obtain ⟨_, hl⟩ := ha.regular ω
    exact progress_ac s x hb hl i
  · intro ω
    obtain ⟨_, hl⟩ := ha.regular ω
    exact progress_slope s x hb hl (fun z ↦ h.guide (a.line ω z)) (ha.partial_price ω) i

end OnlineMetricMatching.Guides
