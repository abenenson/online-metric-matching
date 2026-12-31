module

public import OnlineMetricMatching.Model
public import OnlineMetricMatching.Prices.IndependentCoordinates
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite lotteries for online rules

A finite table of events suffices to preserve every observed cost. Conditional products
then sample the tree rule after the guides. The final estimate can enlarge the ratio
without changing this lottery.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Redirection
open Finset Function Real MeasureTheory Filter
open scoped Classical

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]

/-- Sample a representative in the full-measure set for each possible answer table.
Null tables need no special convention. -/
theorem compress (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ι → Ω → Prop)
    (hp : ∀ i, MeasurableSet {ω | P i ω}) (good : Ω → Prop) (hg : ∀ᵐ ω ∂μ, good ω) :
    ∃ p : Lottery {ω // good ω}, ∀ g : Ω → ℝ,
      (∀ ω ω', good ω → good ω' → (∀ i, P i ω ↔ P i ω') → g ω = g ω') →
      p.mean (fun x ↦ g x.val) = ∫ ω, g ω ∂μ := by
  let c := fun (ω : Ω) (i : ι) ↦ if P i ω then true else false
  have hc : Measurable c := Measurable.of_eval fun i ↦
    Measurable.ite (hp i) measurable_const measurable_const
  let A := fun a ↦ c ⁻¹' {a}
  have hm a : MeasurableSet (A a) := hc (measurableSet_singleton a)
  obtain ⟨ω₀,h₀⟩ := hg.exists
  let rep := fun a ↦ if h : ∃ w : {ω // good ω}, c w.val = a then h.choose else ⟨ω₀,h₀⟩
  let p : Lottery {ω // good ω} := {
    Coin := ι → Bool
    draw := rep
    prob := fun a ↦ μ.real (A a)
    nonneg := fun _ ↦ measureReal_nonneg
    total := by
      unfold A
      rw [sum_measureReal_preimage_singleton univ (fun a _ ↦ hm a)]
      simp }
  refine ⟨p, fun g he ↦ ?_⟩
  have heq : g =ᵐ[μ] fun ω ↦ ∑ a, (A a).indicator (fun _ ↦ g (rep a).val) ω := by
    filter_upwards [hg] with ω hw
    rw [sum_eq_single (c ω)]
    · rw [Set.indicator_of_mem (show ω ∈ A (c ω) from rfl)]
      apply he _ _ hw (rep _).property
      have hr : c (rep (c ω)).val = c ω := by
        have hh : ∃ w : {ω // good ω}, c w.val = c ω := ⟨⟨ω, hw⟩,rfl⟩
        unfold rep
        rw [dite_eq_left hh]
        exact hh.choose_spec
      intro i
      simpa [c, eq_iff_iff] using congrFun hr.symm i
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h ↦ ha (Eq.symm h)) _
    · simp
  rw [integral_congr_ae heq, integral_finsetSum _ (fun a _ ↦
    (integrable_const _).indicator (hm a))]
  apply sum_congr rfl
  intro a _
  rw [integral_indicator_const _ (hm a)]
  rfl

def combineWith {α β : Type} (p : Lottery α) (q : α → Lottery β) : Lottery β where
  Coin := Σ i : p.Coin, (q (p.draw i)).Coin
  prob i := p.prob i.1 * (q (p.draw i.1)).prob i.2
  nonneg _ := mul_nonneg (p.nonneg _) (Lottery.nonneg ..)
  total := by
    rw [Fintype.sum_sigma]
    simp [← mul_sum, Lottery.total]
  draw i := (q (p.draw i.1)).draw i.2

theorem combineWith_mean {α β : Type} (p : Lottery α) (q : α → Lottery β) (f : β → ℝ) :
    (combineWith p q).mean f = p.mean fun a ↦ (q a).mean f := by
  unfold Lottery.mean combineWith
  rw [Fintype.sum_sigma]
  simp only [mul_sum, mul_assoc]

lemma tail_series (a b : ℕ) : ∑ j ∈ Ioc a b, (2:ℝ)^a / 2^j ≤ 1 := by
  by_cases h : a ≤ b
  · have he : (∑ j ∈ Ioc a b, (2:ℝ)^a / 2^j) = 1 - 2^a / 2^b := by
      induction b, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb, ih, pow_succ]
        field_simp
        ring
    rw [he]
    exact sub_le_self _ (by positivity)
  simp [Ioc_eq_empty_of_le (by omega : b ≤ a)]

variable {X S : Type} [MetricSpace X] [Fintype X]

omit [Fintype X] in
lemma extend [Fintype S] {s : S → X} {p : Algorithm X S} {c d : ℝ}
    (h : Competitive s p c) (hle : c ≤ d) : Competitive s p d :=
  fun u hb ↦ (h u hb).trans (mul_le_mul_of_nonneg_right hle (opt_nonneg hb))

end OnlineMetricMatching.Redirection
