module

public import OnlineMetricMatching.RunningTime.UniformCoins.OutputLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Algebra.BigOperators.Expect

/-! A finite fair lottery read from any injection into the machine's cache. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FiniteCoins
open MeasureTheory RunningTime
open scoped BigOperators Classical

/-- A total read, returning zero at the midpoint. -/
def bit (u : ℝ) : Fin 2 := if Tree.Plan.clamp u ≤ 1/2 then 0 else 1

theorem measurable_bit : Measurable bit := by
  exact Measurable.ite (measurableSet_le (by unfold Tree.Plan.clamp; fun_prop)
    measurable_const) measurable_const measurable_const

theorem bit_fair (b : Fin 2) :
    (uniform.map bit).real {b} = 1/2 := by
  rw [measureReal_def, Measure.map_apply measurable_bit (measurableSet_singleton _),
    uniform, Measure.restrict_apply (measurable_bit (measurableSet_singleton _))]
  fin_cases b
  · have e : bit ⁻¹' {0} ∩ Set.Icc 0 1 = Set.Icc 0 (1/2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨hu.1, by simpa [bit, Tree.Plan.clamp_eq hu] using h⟩
      · rintro ⟨h, hl⟩
        have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h, by linarith⟩
        exact ⟨by rw [bit, Tree.Plan.clamp_eq hu, ite_eq_left hl], hu⟩
    change (volume (bit ⁻¹' {0} ∩ Set.Icc 0 1)).toReal = _
    rw [e, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · have e : bit ⁻¹' {1} ∩ Set.Icc 0 1 = Set.Ioc (1/2) 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨by simpa [bit, Tree.Plan.clamp_eq hu] using h, hu.2⟩
      · rintro ⟨h, hl⟩
        have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hl⟩
        exact ⟨by rw [bit, Tree.Plan.clamp_eq hu, ite_eq_right (not_le.mpr h)], hu⟩
    change (volume (bit ⁻¹' {1} ∩ Set.Icc 0 1)).toReal = _
    rw [e, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

variable {ι : Type} [Fintype ι] {T : ℕ} (e : ι ↪ Fin T)

def bits (ω : RunningTime.Tape T) (i : ι) := bit (ω (e i))

theorem bits_law : MeasurePreserving (bits e) (tapeLaw T)
    (Measure.pi fun _ : ι => uniform.map bit) := by
  let _ : IsProbabilityMeasure (uniform.map bit) :=
    (Measure.isProbabilityMeasure_map_iff measurable_bit.aemeasurable).mpr inferInstance
  exact (measurePreserving_pi (fun _ : ι => uniform) (fun _ => uniform.map bit)
    (f := fun _ => bit) (fun _ => ⟨measurable_bit, rfl⟩)).comp (tape_projection e)

theorem bits_integral [DecidableEq ι] (F : (ι → Fin 2) → ℝ) :
    (∫ ω, F (bits e ω) ∂tapeLaw T) = 𝔼 w, F w := by
  have h := bits_law e
  let _ : IsProbabilityMeasure (uniform.map bit) :=
    (Measure.isProbabilityMeasure_map_iff measurable_bit.aemeasurable).mpr inferInstance
  rw [← integral_map h.aemeasurable (measurable_of_finite F).aestronglyMeasurable, h.map_eq,
    integral_fintype Integrable.of_finite, Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def,
    bit_fair, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, div_pow, one_pow]
  ring

theorem bits_observable {X S : Type} [Fintype S] (G : (ι → Fin 2) → Rule X S) :
    ObservableRule (fun ω => G (bits e ω)) := by
  intro n x hn i a
  exact (bits_law e).measurable (Set.to_countable
    {w | (G w).run x hn i = a}).measurableSet

end OnlineMetricMatching.PathAllocation.FiniteCoins
