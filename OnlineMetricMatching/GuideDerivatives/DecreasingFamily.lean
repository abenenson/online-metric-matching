module

public import OnlineMetricMatching.GuideDerivatives.FamilyBudget
public import OnlineMetricMatching.GuideDerivatives.CoordinateTests

/-!
# One decreasing family in the product

Project the family onto its distinct coordinates and use each winning
interval once. The interior rate is bounded only on selected colors.
All endpoint terms are included in the same budget.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Guides (Axis GuideLaw inc diff progress)
open scoped Classical


namespace Integration
open Guides.Joint (Shape Regular Upper probe)
open Scales (ind)

variable {ι α X S : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  [MetricSpace X] [Fintype X] [Fintype S] {n : ℕ}
  {θ : (ι → ℝ) → X → ℝ} {b : ι → ℝ}

def law (b : ι → ℝ) := Measure.pi (fun c ↦ Tree.coin (b c))
def endpoint (b : ι → ℝ) (c : ι) := Tree.density (b c) 1

omit [Fintype ι] [DecidableEq ι] in
lemma endpoint_nn (hb : ∀ c, 1 ≤ b c) (c : ι) : 0 ≤ endpoint b c :=
  (Tree.density_positive (zero_lt_one.trans_le (hb c)) 1).le

omit [DecidableEq ι] in
lemma probability (hb : ∀ c, 1 ≤ b c) : IsProbabilityMeasure (law b) := by
  let h (c : ι) := Tree.coin_probability (zero_lt_one.trans_le (hb c))
  unfold law
  infer_instance

def test (b : ι → ℝ) (c : ι) (m : X → (ι → ℝ) → Prop) (u : X → (ι → ℝ) → ℝ)
    (v : (ι → ℝ) → X → ℝ) :=
  probe c false (Tree.density (b c)) (b c) m u (fun _ ↦ 1) 1 v

structure Test (c : ι) (θ : (ι → ℝ) → X → ℝ) (m : X → (ι → ℝ) → Prop)
    (v : (ι → ℝ) → X → ℝ) where
  lower : X → (ι → ℝ) → ℝ
  shape : Shape c θ v
  regular : Regular v
  event : ∀ x, MeasurableSet {ω | m x ω}
  upper : Upper c false m lower
  interval : ∀ x ω, lower x ω ∈ Set.Icc (0:ℝ) 1

def Test.draw {c : ι} {m : X → (ι → ℝ) → Prop} {v : (ι → ℝ) → X → ℝ}
    (d : Test c θ m v) (hb : ∀ c, 1 ≤ b c) :
    (test b c m d.lower v).Draw (law b) θ := by
  letI h (c : ι) := Tree.coin_probability (zero_lt_one.trans_le (hb c))
  exact Guides.Joint.draw (μ := fun c ↦ Tree.coin (b c)) (i := c)
    (Guides.Joint.decreasing (zero_lt_one.trans_le (hb c))) d.shape d.regular d.event
    d.upper d.interval (fun _ ↦ ⟨zero_le_one,le_rfl⟩) zero_le_one

variable (s : S → X) (x : Fin n → X) (hn : n ≤ Fintype.card S)

def dest (θ : (ι → ℝ) → X → ℝ) (i : Fin n) (ω : ι → ℝ) :=
  s ((Guides.Prefix.select s (θ ω)).run x hn i)

theorem selected (hb : ∀ c, 1 ≤ b c)
    (hm : ∀ y, Measurable (fun ω ↦ θ ω y)) (hl : ∀ ω, LipschitzWith 1 (θ ω))
    (i : Fin n) (e : α ↪ ι) (m : α → X → (ι → ℝ) → Prop)
    (v : α → (ι → ℝ) → X → ℝ) (d : ∀ j, Test (e j) θ (m j) (v j))
    {B : ℝ} (hB : 1 ≤ B) (hs : ∀ ω, ∑ j, ind (m j (x i) ω) * b (e j) ≤ B) :
    (∫ ω, ∑ j, ind (m j (x i) ω) * (v j ω (dest s x hn θ i ω) - v j ω (x i)) ∂law b) ≤
      B * budget s x hn θ (law b) (endpoint b) i := by
  let _ := probability hb
  let a := fun j ↦ test b (e j) (m j) (d j).lower (v j)
  have ha (j) := (d j).draw hb
  have hvalid (j) : (a j).Valid (law b) θ := by
    let _ := (ha j).probability
    exact (ha j).independent.valid (ha j).lines (ha j).density_ac (ha j).density_nn
      (ha j).rate (ha j).lower (ha j).coeff (ha j).cap
  have ht (j) : Integrable (fun ω ↦ inc s x hn θ i ((a j).face ω)) (law b) :=
    Guides.integrable_progress s x hn (θ := fun ω ↦ θ ((a j).face ω))
      (fun y ↦ (hm y).comp (ha j).face) (law b) (fun _ ↦ hl _) i
  have hh := upper_sum (Guides.Prefix.law s x hn hm (law b) hl) (endpoint_nn hb)
    a e i hB hvalid (fun j ↦ (ha j).integrable_diff s x hn hm i) ht
    (fun _ ↦ rfl) (fun _ ↦ one_mul _) (by
      intro ω
      simpa only [a,test,probe,Axis.toll,one_mul] using hs ω)
  simpa only [a,test,probe,Axis.charge,diff,Guides.Joint.sign,Bool.false_eq_true,
    ↓reduceIte,one_mul,dest] using hh

end Integration

end OnlineMetricMatching.SegmentGuides
