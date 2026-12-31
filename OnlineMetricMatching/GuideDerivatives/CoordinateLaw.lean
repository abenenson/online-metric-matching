module

public import OnlineMetricMatching.Guides.PriceProfiles
public import OnlineMetricMatching.Guides.MeasurableRule

/-!
# One price coordinate under resampling

A draw records the law of one coin and the price profiles obtained by varying it. The
family estimate integrates the change in slope between a recommendation and its request.
Measurability of the nested optimum makes this difference integrable.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open MeasureTheory Filter Finset
open scoped Classical

variable {X Ω S : Type} [MetricSpace X] [Fintype X] [MeasurableSpace Ω] [Fintype S]
  {b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → X → ℝ}

/-- Coin information shared across all requests and histories. -/
structure Axis.Draw (a : Axis Ω X) (μ : Measure Ω) (θ : Ω → X → ℝ) where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  independent : a.Independent μ law
  lines : a.Lines θ
  density_ac : AbsolutelyContinuousOnInterval a.density 0 1
  density_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a.density z
  rate : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv a.density z| ≤ a.rate * a.density z
  lower : ∀ x ω, a.lower x ω ∈ Set.Icc (0 : ℝ) 1
  coeff : ∀ x, a.coeff x ∈ Set.Icc 0 a.cap
  cap : 0 ≤ a.cap
  face : Measurable a.face
  slopes : ∀ y, Integrable (fun ω ↦ a.slope ω y) μ

variable (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)

omit [IsProbabilityMeasure μ] in
theorem Axis.Draw.integrable_diff {a : Axis Ω X} (d : a.Draw μ θ)
    (hm : ∀ y, Measurable (fun ω ↦ θ ω y)) (i : Fin b) :
    Integrable (diff s x hb (fun ω ↦ Prefix.select s (θ ω)) i a) μ := by
  let y (ω : Ω) := s ((Prefix.select s (θ ω)).run x hb i)
  have he (v : X) : MeasurableSet {ω | y ω = v} := by
    have h := Prefix.measurable_select s hm
      (fun g ↦ if s (g.run x hb i) = v then true else false)
    simpa [y, Set.preimage] using h (measurableSet_singleton true)
  have hsum : (fun ω ↦ a.slope ω (y ω)) = fun ω ↦
      ∑ v, {z | y z = v}.indicator (fun z ↦ a.slope z v) ω := by
    ext ω
    simp [Set.indicator]
  have h₁ : Integrable (fun ω ↦ a.slope ω (y ω)) μ := by
    rw [hsum]
    exact integrable_finsetSum _ fun v _ ↦ (d.slopes v).indicator (he v)
  exact h₁.sub (d.slopes _)

end OnlineMetricMatching.Guides
