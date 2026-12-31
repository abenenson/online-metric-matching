module

public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace
public import OnlineMetricMatching.Prices.IndependentCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Changes of a threshold test

When the two tests disagree, the threshold belongs to an interval whose length is
controlled by the distance between the sites. The shared uniform draw uses this
bound for each growth class before the probabilities are summed over scales.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Scales
open Real MeasureTheory Finset OnlineMetricMatching.Tree
open scoped Classical

variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def uniform : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · simp [ind, hp, h hp]
  simpa [ind, hp] using ind_nn Q

lemma obs {Ω : Type} [MeasurableSpace Ω] {P : Ω → Prop}
    (h : MeasurableSet {z | P z}) : Observable (fun z ↦ ind (P z)) 1 :=
  ⟨Measurable.ite h measurable_const measurable_const, fun _ ↦ ind_nn _, fun _ ↦ ind_le _⟩

def chance (μ : Measure Ω) (P : Ω → Prop) := ∫ z, ind (P z) ∂μ

/-- Marginal density bound on ordinary threshold coins. -/
structure BoundedCoin (μ : Measure Ω) (Z : Ω → ℝ) (C : ℝ) : Prop where
  meas : Measurable Z
  interval : ∀ a b : ℝ, a ≤ b → chance μ (fun z ↦ Z z ∈ Set.Icc a b) ≤ C * (b - a)

variable [MetricSpace X]

def changed (F : Ω → X → Prop) (x y : X) (z : Ω) := ¬ (F z x ↔ F z y)

omit [MetricSpace X] in
lemma changed_meas {F : Ω → X → Prop} (h : ∀ x, MeasurableSet {z | F z x}) (x y : X) :
    MeasurableSet {z | changed F x y z} := by
  have he : {z | changed F x y z} =
      ({z | F z x} ∩ {z | F z y}ᶜ) ∪ ({z | F z y} ∩ {z | F z x}ᶜ) := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, changed]
    tauto
  rw [he]
  exact ((h x).inter (h y).compl).union ((h y).inter (h x).compl)

lemma near_meas {F : Ω → X → Prop} {Z : Ω → ℝ} {r a : ℝ} {U : Finset X}
    (hz : Measurable Z) (he : ∀ z x, F z x ↔ near x U (a + r * Z z)) (x : X) :
    MeasurableSet {z | F z x} := by
  have eq : {z | F z x} = ⋃ y ∈ U, {z | dist x y ≤ a + r * Z z} := by
    ext; simp [he, near]
  rw [eq]
  exact U.finite_toSet.measurableSet_biUnion fun y _ ↦
    measurableSet_le measurable_const (by fun_prop)

lemma threshold {F : Ω → X → Prop} {Z : Ω → ℝ} {r a C : ℝ} {U : Finset X}
    (hz : BoundedCoin μ Z C) (hc : 0 ≤ C) (hr : 0 < r)
    (he : ∀ z x, F z x ↔ near x U (a + r * Z z)) (x y : X) :
    chance μ (changed F x y) ≤ C * (dist x y / r) := by
  by_cases hu : U.Nonempty
  · obtain ⟨u, hux, hmin⟩ := exists_min_image U (dist x) hu
    obtain ⟨v, hvy, hmin'⟩ := exists_min_image U (dist y) hu
    let l := (min (dist x u) (dist y v) - a) / r
    let b := (max (dist x u) (dist y v) - a) / r
    have hl : l ≤ b := div_le_div_of_nonneg_right
      (sub_le_sub (min_le_max ..) le_rfl) hr.le
    have hi : MeasurableSet {z | Z z ∈ Set.Icc l b} := measurableSet_Icc.preimage hz.meas
    apply le_trans _ ((hz.interval l b hl).trans (mul_le_mul_of_nonneg_left _ hc))
    · apply integral_mono ((obs (changed_meas (near_meas hz.meas he) x y)).integrable _)
        ((obs hi).integrable _)
      intro z
      apply ind_mono
      have hx : F z x ↔ dist x u ≤ a + r * Z z :=
        (he z x).trans ⟨fun ⟨w, hw, hd⟩ ↦ (hmin w hw).trans hd, fun hd ↦ ⟨u, hux, hd⟩⟩
      have hy : F z y ↔ dist y v ≤ a + r * Z z :=
        (he z y).trans ⟨fun ⟨w, hw, hd⟩ ↦ (hmin' w hw).trans hd, fun hd ↦ ⟨v, hvy, hd⟩⟩
      intro h
      change l ≤ Z z ∧ Z z ≤ b
      unfold l b
      rw [div_le_iff₀ hr, le_div_iff₀ hr]
      unfold changed at h
      rw [hx, hy] at h
      constructor
      · by_contra! hh
        exact h (iff_of_false (by linarith [min_le_left (dist x u) (dist y v)])
          (by linarith [min_le_right (dist x u) (dist y v)]))
      · by_contra! hh
        exact h (iff_of_true (by linarith [le_max_left (dist x u) (dist y v)])
          (by linarith [le_max_right (dist x u) (dist y v)]))
    · unfold b l
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hr.le
      rcases le_total (dist x u) (dist y v) with h | h
      · rw [max_eq_right h, min_eq_left h]
        linarith [hmin' u hux, dist_triangle_left y u x]
      rw [max_eq_left h, min_eq_right h]
      linarith [hmin v hvy, dist_triangle x y v]
  rw [not_nonempty_iff_eq_empty] at hu
  simp [chance, changed, ind, he, hu, near]
  exact mul_nonneg hc (div_nonneg dist_nonneg hr.le)

end OnlineMetricMatching.Scales
