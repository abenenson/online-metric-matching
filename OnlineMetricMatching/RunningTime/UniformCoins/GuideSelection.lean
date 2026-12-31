module

public import OnlineMetricMatching.RunningTime.UniformCoins.OutputLaw
public import OnlineMetricMatching.GuideDerivatives.SelectedDerivative

/-!
# Integrating any observable priced optimum

The derivative identity uses only the occupied set of a priced optimum on
each prefix. Observable action fibers suffice for integrability, allowing
an augmenting-path implementation to use its own deterministic tie order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Offers
open SegmentGuides.Integration
open Guides (Axis GuideLaw inc diff)
open Guides.Joint (probe)

variable {ι α X S : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  [MetricSpace X] [Fintype X] [Fintype S] {n : ℕ}
  {θ : (ι → ℝ) → X → ℝ} {b : ι → ℝ}

variable (s : S → X) (x : Fin n → X) (hn : n ≤ Fintype.card S)
  {G : (ι → ℝ) → Rule X S} (hmG : ObservableRule G) (hg : ∀ ω, Guides.Guide s (θ ω) (G ω))

def site (G : (ι → ℝ) → Rule X S) (i : Fin n) (ω : ι → ℝ) := s ((G ω).run x hn i)

include hmG in
omit [DecidableEq ι] [MetricSpace X] [Fintype X] in
lemma slope_integrable {a : Axis (ι → ℝ) X} (d : a.Draw (law b) θ) (i : Fin n) :
    Integrable (diff s x hn G i a) (law b) := by
  have he : (fun ω ↦ a.slope ω (site s x hn G i ω)) = fun ω ↦
      ∑ t : S, {z | (G z).run x hn i = t}.indicator (fun z ↦ a.slope z (s t)) ω := by
    funext ω
    simp [Set.indicator,site]
  have hint : Integrable (fun ω ↦ a.slope ω (site s x hn G i ω)) (law b) := by
    rw [he]
    exact integrable_finsetSum _ fun t _ ↦ (d.slopes _).indicator (hmG x hn i t)
  exact hint.sub (d.slopes _)

include hmG hg

theorem selected (hb : ∀ c, 1 ≤ b c)
    (hm : ∀ y, Measurable (fun ω ↦ θ ω y)) (hl : ∀ ω, LipschitzWith 1 (θ ω))
    (i : Fin n) (e : α ↪ ι) (m : α → X → (ι → ℝ) → Prop)
    (v : α → (ι → ℝ) → X → ℝ) (d : ∀ j, Integration.Test (e j) θ (m j) (v j))
    {B : ℝ} (hB : 1 ≤ B) (hs : ∀ ω, ∑ j, ind (m j (x i) ω) * b (e j) ≤ B) :
    (∫ ω, ∑ j, ind (m j (x i) ω) * (v j ω (site s x hn G i ω) - v j ω (x i)) ∂law b) ≤
      B * Integration.budget s x hn θ (law b) (endpoint b) i := by
  let _ := probability hb
  let a := fun j ↦ Integration.test b (e j) (m j) (d j).lower (v j)
  have ha (j) := (d j).draw hb
  have hvalid (j) : (a j).Valid (law b) θ := by
    let _ := (ha j).probability
    exact (ha j).independent.valid (ha j).lines (ha j).density_ac (ha j).density_nn
      (ha j).rate (ha j).lower (ha j).coeff (ha j).cap
  have ht (j) : Integrable (fun ω ↦ inc s x hn θ i ((a j).face ω)) (law b) :=
    Guides.integrable_progress s x hn (θ := fun ω ↦ θ ((a j).face ω))
      (fun y ↦ (hm y).comp (ha j).face) (law b) (fun _ ↦ hl _) i
  have hG : GuideLaw (law b) s x hn θ G :=
    ⟨hl,hg,Guides.integrable_progress s x hn hm (law b) hl⟩
  have hh := upper_sum hG (endpoint_nn hb)
    a e i hB hvalid (fun j ↦ slope_integrable s x hn hmG (ha j) i) ht
    (fun _ ↦ rfl) (fun _ ↦ one_mul _) (by
      intro ω
      simpa only [a,Integration.test,probe,Axis.toll,one_mul] using hs ω)
  simpa only [a,Integration.test,probe,Axis.charge,diff,Guides.Joint.sign,Bool.false_eq_true,
    ↓reduceIte,one_mul,site] using hh

variable
  (hb : ∀ c, 1 ≤ b c)
  (hm : ∀ y, Measurable (fun ω ↦ θ ω y)) (hl : ∀ ω, LipschitzWith 1 (θ ω))

include hb hm hl in
theorem fixed (i : Fin n) (c : ι) (v : X → ℝ)
    (h : ∀ (ω : ι → ℝ) x, ∃ d, ∀ t, θ (update ω c t) x = d + v x * Tree.Plan.clamp t) :
    (∫ ω, v (site s x hn G i ω) - v (x i) ∂law b) ≤
      b c * Integration.budget s x hn θ (law b) (endpoint b) i := by
  let e : Unit ↪ ι := ⟨fun _ ↦ c, fun _ _ _ ↦ Subsingleton.elim ..⟩
  simpa [ind] using selected s x hn hmG hg hb hm hl i e (fun _ _ _ ↦ True)
    (fun _ _ x ↦ v x) (fun _ ↦ linear c v h) (hb c) (by simp [ind]; exact le_rfl)

include hb hm hl in
theorem winning {α : Type} [Fintype α] (i : Fin n) (e : α ↪ ι)
    (m : α → X → (ι → ℝ) → Prop) (v : α → (ι → ℝ) → X → ℝ)
    (d : ∀ j, Integration.Test (e j) θ (m j) (v j)) (w : (ι → ℝ) → α)
    (hw : ∀ j ω, m j (x i) ω ↔ w ω = j) {B : ℝ}
    (hB : 1 ≤ B) (hr : ∀ j, b (e j) ≤ B) :
    (∫ ω, v (w ω) ω (site s x hn G i ω) - v (w ω) ω (x i) ∂law b) ≤
      B * Integration.budget s x hn θ (law b) (endpoint b) i := by
  have he (ω : ι → ℝ) (F : α → ℝ) : ∑ j, ind (m j (x i) ω) * F j = F (w ω) := by
    simp [ind,hw]
  have ht := selected s x hn hmG hg hb hm hl i e m v d hB (fun ω ↦
    (he ω (fun j ↦ b (e j))).trans_le (hr _))
  simpa only [he] using ht

end Offers

end OnlineMetricMatching.RunningTime
