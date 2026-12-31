module

public import OnlineMetricMatching.GuideDerivatives.DecreasingFamily

/-!
# Winning intervals and fixed coins

A winning color contributes just its own partial derivative. A single
fixed coordinate is the one-element case, so its signed price difference
is controlled without passing to a positive part. The winning sets come from
`SplitCompetition/WinningInterval.lean`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Guides (Axis GuideLaw inc diff progress)
open scoped Classical


namespace Integration
open Scales (ind)

variable {ι X S : Type} [Fintype ι] [DecidableEq ι]
  [MetricSpace X] [Fintype X] [Fintype S] {n : ℕ}
  {θ : (ι → ℝ) → X → ℝ} {b : ι → ℝ}

def linear (c : ι) (v : X → ℝ)
    (h : ∀ (ω : ι → ℝ) x, ∃ d, ∀ t, θ (update ω c t) x = d + v x * Tree.Plan.clamp t) :
    Test c θ (fun _ _ ↦ True) (fun _ x ↦ v x) where
  lower _ _ := 0
  shape ω x := by
    obtain ⟨d,hd⟩ := h ω x
    refine ⟨⟨d,v x,0,0⟩,fun t ↦ ?_,fun t _ _ ↦ ?_⟩
    · simp only [hd,Axis.Profile.val,zero_mul,add_zero]
      rfl
    simp [Axis.Profile.slope]
  regular x := ⟨measurable_const,|v x|,fun _ ↦ le_rfl⟩
  event _ := by simp
  upper _ _ := ae_of_all _ fun _ ht ↦ iff_of_true trivial ht.1
  interval _ _ := ⟨le_rfl,zero_le_one⟩

variable (s : S → X) (x : Fin n → X) (hn : n ≤ Fintype.card S)
  (hb : ∀ c, 1 ≤ b c)
  (hm : ∀ y, Measurable (fun ω ↦ θ ω y)) (hl : ∀ ω, LipschitzWith 1 (θ ω))

include hb hm hl in
theorem fixed (i : Fin n) (c : ι) (v : X → ℝ)
    (h : ∀ (ω : ι → ℝ) x, ∃ d, ∀ t, θ (update ω c t) x = d + v x * Tree.Plan.clamp t) :
    (∫ ω, v (dest s x hn θ i ω) - v (x i) ∂law b) ≤
      b c * budget s x hn θ (law b) (endpoint b) i := by
  let e : Unit ↪ ι := ⟨fun _ ↦ c, fun _ _ _ ↦ Subsingleton.elim ..⟩
  simpa [ind] using selected s x hn hb hm hl i e (fun _ _ _ ↦ True)
    (fun _ _ x ↦ v x) (fun _ ↦ linear c v h) (hb c) (by simp [ind]; exact le_rfl)

include hb hm hl in
theorem winning {α : Type} [Fintype α] (i : Fin n) (e : α ↪ ι)
    (m : α → X → (ι → ℝ) → Prop) (v : α → (ι → ℝ) → X → ℝ)
    (d : ∀ j, Test (e j) θ (m j) (v j)) (w : (ι → ℝ) → α)
    (hw : ∀ j ω, m j (x i) ω ↔ w ω = j) {B : ℝ}
    (hB : 1 ≤ B) (hr : ∀ j, b (e j) ≤ B) :
    (∫ ω, v (w ω) ω (dest s x hn θ i ω) - v (w ω) ω (x i) ∂law b) ≤
      B * budget s x hn θ (law b) (endpoint b) i := by
  have he (ω : ι → ℝ) (F : α → ℝ) : ∑ j, ind (m j (x i) ω) * F j = F (w ω) := by
    simp [ind,hw]
  have ht := selected s x hn hb hm hl i e m v d hB (fun ω ↦
    (he ω (fun j ↦ b (e j))).trans_le (hr _))
  simpa only [he] using ht

include hm hl in
theorem selected_derivative_le {α : Type} [Fintype α] (k : ℕ) (N : ℕ) (sizes : ι → ℕ)
    (hk : ∀ c, 1 ≤ rate k (sizes c)) (hN : 1 ≤ rate k N)
    (i : Fin n) (e : α ↪ ι) (m : α → X → (ι → ℝ) → Prop)
    (v : ι → (ι → ℝ) → X → ℝ)
    (d : ∀ j, Test (e j) θ (m j) (v (e j))) (w : (ι → ℝ) → α)
    (hw : ∀ j ω, m j (x i) ω ↔ w ω = j) (hr : ∀ j, sizes (e j) = N) :
    WinningDerivativeBound k (fun f ↦ ∫ ω, f ω ∂law (fun c ↦ rate k (sizes c)))
      (fun c ω ↦ update ω c 1) sizes N (inc s x hn θ i)
      (fun c ω ↦ v c ω (dest s x hn θ i ω) - v c ω (x i)) (fun ω ↦ e (w ω)) :=
  winning s x hn hk hm hl i e m (fun j ↦ v (e j)) d w hw hN
    (fun j ↦ le_of_eq (congrArg (rate k) (hr j)))

end Integration

end OnlineMetricMatching.SegmentGuides
