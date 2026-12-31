module

public import OnlineMetricMatching.Guides.MeasurableRule
public import OnlineMetricMatching.GuideDerivatives.IncrementBudget
public import OnlineMetricMatching.GrowthAndCuts.SharedThreshold

/-!
# One budget over the coordinate faces

For a fixed nested guide sum the increment on the interior and on every
upper face. This single positive functional pays for any family whose
winning events are disjoint. The face comparison uses the same prefix rule
as the interior and the same terminal offline bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Guides (Axis GuideLaw inc diff progress)
open scoped Classical


namespace Integration

variable {ι X S : Type} [Fintype ι] [DecidableEq ι]
  [MetricSpace X] [Fintype S] {n : ℕ} (s : S → X) (x : Fin n → X) (hn : n ≤ Fintype.card S)
  (θ : (ι → ℝ) → X → ℝ) (μ : Measure (ι → ℝ)) (ρ : ι → ℝ)

/-- Endpoint contribution on one coordinate of the joint product. -/
def face (i : Fin n) (c : ι) :=
  ρ c * ∫ ω, inc s x hn θ i (update ω c 1) ∂μ

def budget (i : Fin n) :=
  (∫ ω, inc s x hn θ i ω ∂μ) + ∑ c, face s x hn θ μ ρ i c

variable {s x hn θ μ ρ} {G : (ι → ℝ) → Rule X S}

omit [Fintype ι] in
lemma face_nn (h : GuideLaw μ s x hn θ G) (hρ : ∀ c, 0 ≤ ρ c) (i : Fin n) (c : ι) :
    0 ≤ face s x hn θ μ ρ i c :=
  mul_nonneg (hρ _) (integral_nonneg fun _ ↦ Guides.progress_nonneg s _ x hn (h.normalized _) i)

lemma budget_nn (h : GuideLaw μ s x hn θ G) (hρ : ∀ c, 0 ≤ ρ c) (i : Fin n) :
    0 ≤ budget s x hn θ μ ρ i :=
  add_nonneg (integral_nonneg fun _ ↦ Guides.progress_nonneg s _ x hn (h.normalized _) i)
    (sum_nonneg fun c _ ↦ face_nn h hρ i c)

lemma total [IsProbabilityMeasure μ] (h : GuideLaw μ s x hn θ G)
    (hm : ∀ y, Measurable (fun ω ↦ θ ω y))
    (hρ : ∀ c, 0 ≤ ρ c) (ht : ∑ c, ρ c ≤ 1) :
    ∑ i, budget s x hn θ μ ρ i ≤ 4 * opt s x := by
  unfold budget
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ) (f := face s x hn θ μ ρ)]
  have hf (c : ι) : ∑ i, face s x hn θ μ ρ i c ≤ ρ c * (2 * opt s x) := by
    unfold face
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hρ c)
    let ψ := fun ω : ι → ℝ ↦ θ (update ω c 1)
    have hψ (y : X) : Measurable (fun ω ↦ ψ ω y) := (hm y).comp measurable_update_left
    exact (Guides.Prefix.law s x hn hψ μ (fun _ ↦ h.normalized _)).budget
  apply (add_le_add h.budget (sum_le_sum fun c _ ↦ hf c)).trans
  rw [← sum_mul]
  nlinarith [opt_nonneg (v := s) (x := x) hn]

variable {α : Type} [Fintype α]

/-- Bound the sum of derivative integrals over disjoint upper intervals. -/
theorem upper_sum (h : GuideLaw μ s x hn θ G) (hρ : ∀ c, 0 ≤ ρ c)
    (a : α → Axis (ι → ℝ) X) (e : α ↪ ι) (i : Fin n) {b : ℝ} (hb : 1 ≤ b)
    (ha : ∀ j, (a j).Valid μ θ)
    (hd : ∀ j, Integrable (diff s x hn G i (a j)) μ)
    (he : ∀ j, Integrable (fun ω ↦ inc s x hn θ i ((a j).face ω)) μ)
    (hf : ∀ j, (a j).face = fun ω ↦ update ω (e j) 1)
    (ht : ∀ j, (a j).tax = ρ (e j))
    (hm : ∀ ω, ∑ j, (a j).toll (x i) ω ≤ b) :
    (∫ ω, ∑ j, (a j).charge (x i) (diff s x hn G i (a j)) ω ∂μ) ≤
      b * budget s x hn θ μ ρ i := by
  have hu j (_ : j ∈ univ) := (ha j).charge_integrable (x i) (hd j)
  have hv j (_ : j ∈ univ) : Integrable (fun ω ↦ (a j).toll (x i) ω * inc s x hn θ i ω) μ :=
    (ha j).toll_integrable (x i) (h.integrable i)
  rw [integral_finsetSum _ hu]
  apply (sum_le_sum fun j _ ↦ h.integrate (ha j) i (hd j) (he j)).trans
  rw [sum_add_distrib, budget, mul_add]
  apply add_le_add
  · rw [← integral_finsetSum _ hv, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ hv) ((h.integrable i).const_mul b) fun ω ↦ ?_
    change ∑ j, (a j).toll (x i) ω * inc s x hn θ i ω ≤ _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hm ω) (Guides.progress_nonneg s _ x hn (h.normalized ω) i)
  have hp := face_nn h hρ i
  apply le_trans _ (le_mul_of_one_le_left (sum_nonneg fun c _ ↦ hp c) hb)
  simp only [ht,hf]
  change ∑ j, face s x hn θ μ ρ i (e j) ≤ _
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hp c

end Integration

end OnlineMetricMatching.SegmentGuides
