module

public import OnlineMetricMatching.Guides.NestedMatching
public import OnlineMetricMatching.Guides.OrientedIntegration
public import OnlineMetricMatching.Prices.RandomOrder

/-!
# A measurable choice of guide

Fix one rule for each weak comparison table of priced assignment costs.
A single table suffices for every feasible history. This retains ties
and makes the finite rule choice measurable in the price vector. The experiment uses this
choice to integrate the cost of each history.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open MeasureTheory Function Finset
open scoped Classical

variable {X S Ω : Type} [MetricSpace X] [Fintype S] [MeasurableSpace Ω]
  {b : ℕ} (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)
  {θ : Ω → X → ℝ} (hm : ∀ y, Measurable (fun ω ↦ θ ω y))

include hm

omit [Fintype S] in
theorem measurable_priced (a : Fin b → S) :
    Measurable (fun ω ↦ priced s x (θ ω) a) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ ↦ hm (s (a i)))

theorem measurable_value : Measurable (fun ω ↦ value s (θ ω) x) :=
  Measurable.sInf (f := fun a ω ↦ priced s x (θ ω) a)
    (Set.toFinite {a : Fin b → S | Injective a}).countable
    (fun a _ ↦ measurable_priced s x hm a)

theorem measurable_progress (i : Fin b) :
    Measurable (inc s x hb θ i) := by
  induction x using Fin.consInduction with
  | elim0 => exact Fin.elim0 i
  | cons y x ih =>
    cases i using Fin.cases with
    | succ i => unfold inc; simp only [progress, Fin.cases_succ, Fin.tail_cons]
                exact ih (Nat.le_of_succ_le hb) i
    | zero =>
      unfold inc
      simp only [progress, Fin.cases_zero, Fin.cons_zero, Fin.tail_cons]
      exact ((measurable_value s (push y x) hm).sub (measurable_value s x hm)).sub (hm y)

theorem integrable_progress (μ : Measure Ω) [IsFiniteMeasure μ]
    (hl : ∀ ω, LipschitzWith 1 (θ ω)) (i : Fin b) :
    Integrable (inc s x hb θ i) μ := by
  refine Integrable.of_bound (measurable_progress s x hb hm i).aestronglyMeasurable
    (2 * opt s x) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, inc, abs_of_nonneg (progress_nonneg s _ x hb (hl ω) i)]
  exact (single_le_sum (f := progress s (θ ω) x hb)
    (fun l _ ↦ progress_nonneg s _ x hb (hl ω) l) (mem_univ i)).trans
      (sum_progress_le s _ x hb (hl ω))

omit hm

namespace Prefix

abbrev Entry (X S : Type) [Fintype S] :=
  Σ i : Fin (Fintype.card S + 1), (Fin i.val → X) × (Fin i.val → S)

def table (t : X → ℝ) (i : Entry X S) := priced s i.2.1 t i.2.2

def representative (c : Tree.Code (Entry X S)) : X → ℝ :=
  if h : ∃ t, Tree.code (table s t) = c then h.choose else fun _ ↦ 0

def select (t : X → ℝ) := rule s (representative s (Tree.code (table s t)))

theorem select_guide (t : X → ℝ) : Guide s t (select s t) := by
  let u := representative s (Tree.code (table s t))
  have h : Tree.code (table s u) = Tree.code (table s t) := by
    have he : ∃ v, Tree.code (table s v) = Tree.code (table s t) := ⟨t, rfl⟩
    unfold u representative
    rw [dite_eq_left he]
    exact he.choose_spec
  intro b y hy
  obtain ⟨a, ha, hr, hl⟩ := guide_rule s u y hy
  let e (d : Fin b → S) : Entry X S := ⟨⟨b, Nat.lt_succ_of_le hy⟩, y, d⟩
  exact ⟨a, ha, hr, fun d hd ↦ (Tree.same_le h (e a) (e d)).mp (hl d hd)⟩

include hm

theorem measurable_select [Fintype X] {Y : Type} [MeasurableSpace Y] (g : Rule X S → Y) :
    Measurable (fun ω ↦ g (select s (θ ω))) := by
  have ht (i : Entry X S) : Measurable (fun ω ↦ table s (θ ω) i) :=
    measurable_priced s i.2.1 hm i.2.2
  exact (measurable_of_finite (fun c ↦ g (rule s (representative s c)))).comp
    (Tree.measurable_code ht)

theorem law (μ : Measure Ω) [IsFiniteMeasure μ] (hl : ∀ ω, LipschitzWith 1 (θ ω)) :
    GuideLaw μ s x hb θ (fun ω ↦ select s (θ ω)) :=
  ⟨hl, fun ω ↦ select_guide s (θ ω), integrable_progress s x hb hm μ hl⟩

end Prefix
end OnlineMetricMatching.Guides
