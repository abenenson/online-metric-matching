module

public import OnlineMetricMatching.Prices.MinimumDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The finite law of the private order

The real coins only affect choices through finitely many weak comparisons.
Keeping both directions of each comparison also retains all ties. The node rule samples this
finite order, and guides reuse the comparison tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Function MeasureTheory Finset
open scoped Classical
variable {S Ω : Type} [Fintype S]

abbrev Code (S : Type) := S → S → Bool

def code (p : S → ℝ) : Code S := fun i j ↦ if p i ≤ p j then true else false

omit [Fintype S] in
theorem same_le {p q : S → ℝ} (h : code p = code q) (i j : S) :
    p i ≤ p j ↔ q i ≤ q j := by
  simpa [code] using congrFun (congrFun h i) j

theorem same_chosen (T : Task S) {p q : S → ℝ} (h : code p = code q) :
    T.chosen p = T.chosen q := by
  have hp := T.fill p
  have hq := T.fill q
  apply eq_of_subset_of_card_le _ (by rw [hp.size, hq.size])
  intro i hi
  by_contra ho
  have ht : ¬ T.chosen q ⊆ T.chosen p := by
    intro he
    exact ho (eq_of_subset_of_card_le he (by rw [hp.size, hq.size]) ▸ hi)
  obtain ⟨j, hj, hj'⟩ := not_subset.mp ht
  have h₁ := hp.cheaper hi (fun e ↦ ho (hq.forced e)) (hq.inside hj) hj'
  have h₂ := hq.cheaper hj (fun e ↦ hj' (hp.forced e)) (hp.inside hi) ho
  apply not_le_of_gt h₂
  rw [Prod.Lex.toLex_le_toLex']
  have hh := Prod.Lex.toLex_le_toLex'.mp h₁.le
  exact ⟨(same_le h i j).mp hh.1, fun e ↦
    hh.2 (le_antisymm hh.1 ((same_le h j i).mpr (le_of_eq e.symm)))⟩

theorem same_out (a : Arrival S) {p q : S → ℝ} (h : code p = code q) :
    a.out p = a.out q := by
  have hm : a.out p ∈ a.after.chosen p := by rw [(a.out_spec p).2.2]; simp
  rw [same_chosen _ h, (a.out_spec q).2.2, ← same_chosen a.toTask h] at hm
  exact (mem_insert.mp hm).resolve_right (a.out_spec p).2.1

def reprPrice (c : Code S) : S → ℝ :=
  if h : ∃ p, code p = c then h.choose else fun _ ↦ 0

omit [Fintype S] in
theorem code_repr (p : S → ℝ) : code (reprPrice (code p)) = code p := by
  have h : ∃ q, code q = code p := ⟨p, rfl⟩
  rw [reprPrice, dite_eq_left h]
  exact h.choose_spec

variable [MeasurableSpace Ω] {p : Ω → S → ℝ} (hp : ∀ s, Measurable (fun z ↦ p z s))
include hp

omit [Fintype S] in
theorem measurable_code : Measurable (fun z ↦ code (p z)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurableSet_le (hp i) (hp j)) measurable_const measurable_const

theorem measurable_order {Y : Type} [MeasurableSpace Y] (g : (S → ℝ) → Y)
    (hg : ∀ p q, code p = code q → g p = g q) :
    Measurable (fun z ↦ g (p z)) := by
  have he : (fun z ↦ g (p z)) = (g ∘ reprPrice) ∘ (fun z ↦ code (p z)) :=
    funext fun z ↦ hg _ _ (code_repr _).symm
  rw [he]
  exact (measurable_of_finite _).comp (measurable_code hp)

theorem measurable_out (a : Arrival S) (g : S → ℝ) :
    Measurable (fun z ↦ g (a.out (p z))) :=
  measurable_order hp (fun q ↦ g (a.out q)) (fun _ _ h ↦ congrArg _ (same_out a h))

theorem measurable_inc (a : Arrival S) : Measurable (fun z ↦ a.inc (p z)) := by
  simp_rw [Arrival.inc_eq]
  apply Measurable.sub _ (hp a.s)
  have he : (fun z ↦ p z (a.out (p z))) =
      fun z ↦ ∑ i, (if a.out (p z) = i then (1 : ℝ) else 0) * p z i := by
    funext z; simp
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_out hp a (fun s ↦ if s = i then 1 else 0)).mul (hp i)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Push forward the coin measure to a lottery over representative price vectors. -/
def orderLaw (hp : ∀ s, Measurable (fun z ↦ p z s)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lottery (S → ℝ) where
  Coin := Code S
  draw := reprPrice
  prob c := μ.real ((fun z ↦ code (p z)) ⁻¹' {c})
  nonneg _ := measureReal_nonneg
  total := by
    rw [sum_measureReal_preimage_singleton univ
      (fun c _ ↦ measurable_code hp (measurableSet_singleton c))]
    simp

theorem mean_orderLaw (g : (S → ℝ) → ℝ) (hg : ∀ p q, code p = code q → g p = g q) :
    (orderLaw hp μ).mean g = ∫ z, g (p z) ∂μ := by
  let A := fun c : Code S ↦ (fun z ↦ code (p z)) ⁻¹' {c}
  have hm (c) : MeasurableSet (A c) := measurable_code hp (measurableSet_singleton c)
  have he (z) : g (p z) = ∑ c, (A c).indicator (fun _ ↦ g (reprPrice c)) z := by
    rw [sum_eq_single (code (p z))]
    · rw [Set.indicator_of_mem (show z ∈ A (code (p z)) from rfl)]
      exact hg _ _ (code_repr _).symm
    · intro c _ hc
      exact Set.indicator_of_notMem (fun h ↦ hc (Eq.symm h)) _
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun c _ ↦ (integrable_const _).indicator (hm c))]
  apply sum_congr rfl
  intro c _
  rw [integral_indicator_const _ (hm c)]
  rfl

end OnlineMetricMatching.Tree
