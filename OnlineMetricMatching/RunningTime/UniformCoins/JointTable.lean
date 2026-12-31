module

public import OnlineMetricMatching.RunningTime.UniformCoins.GuideSelection
public import OnlineMetricMatching.GuideDerivatives.JointRecommendations

/-!
# One law for all winning labels and all responses

For fixed geometry, keep every comparison needed by redirection on one
finite table. Its measurable fibers preserve the expectations of all
observables that depend on these answers. The guide selector is a parameter
and may use any measurable rule of ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Offers
open Competition
variable {X : Type} [MetricSpace X] [Fintype X] {k j : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}
variable {S : Type} [Fintype S] {n : ℕ}

abbrev FamilyOfRules (k : ℕ) (N : Nets X) (S : Type) [Fintype S] :=
  ↥(guides k) → Sample k N → Rule X S

variable (G : FamilyOfRules k N S)

def Optimal (hk : Space k X) (hn : Valid k u σ N) (v : S → X) :=
  ∀ (t : ↥(guides k)) ω, @Guides.Guide X S (Auxiliary.metric hk hn t) _ v (θ u σ N t ω) (G t ω)

def ask (u : ℝ) (σ : Offset k) : Question k X S → Sample k N → Prop
  | .inl (j,x,y), ω => winner k u σ N (colors ω) j x = y
  | .inr (t,a), ω => response a (G t ω)

def answers (u : ℝ) (σ : Offset k) (ω : Sample k N) (a : Question k X S) :=
  if ask G u σ a ω then true else false

lemma answers_meas (hm : ∀ t, ObservableRule (G t)) (u : ℝ) (σ : Offset k) :
    Measurable (answers G u σ) := by
  apply Measurable.of_eval
  intro a
  have ha : MeasurableSet {ω | ask G u σ a ω} := by
    rcases a with ⟨j,x,y⟩ | ⟨t,a⟩
    · exact measurable_winner (color_meas (k := k) (N := N)) k u σ N j x (· = y)
    exact hm t _ _ _ _
  unfold answers
  exact Measurable.ite ha measurable_const measurable_const

structure EqualAnswers (u : ℝ) (σ : Offset k) (ω z : Sample k N) : Prop where
  win : ∀ j ∈ levels k, ∀ x, winner k u σ N (colors ω) j x = winner k u σ N (colors z) j x
  run : ∀ t, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    (G t ω).run x h = (G t z).run x h

lemma agree_of_ask {ω z : Sample k N} (he : ∀ a, ask G u σ a ω ↔ ask G u σ a z) :
    EqualAnswers G u σ ω z := by
  constructor
  · intro j hj x
    exact (he (.inl (⟨j,hj⟩,x,winner k u σ N (colors z) j x))).mpr rfl
  intro t n x h
  funext i
  let a : History X S := ⟨⟨n,Nat.lt_succ_of_le h⟩,x,i,(G t z).run x h i⟩
  exact (he (.inr (t,a))).mpr rfl

def TableLaw (u : ℝ) (σ : Offset k) (P : Lottery (Sample k N)) :=
  ∀ f : Sample k N → ℝ, (∀ ω z, EqualAnswers G u σ ω z → f ω = f z) →
    P.mean f = ∫ ω, f ω ∂μ k N

lemma project_table (hm : ∀ t, ObservableRule (G t)) (u : ℝ) (σ : Offset k) :
    ∃ P, TableLaw G u σ P := by
  let _ : IsProbabilityMeasure (μ k N) := Integration.probability rates_ge
  have hq (a : Question k X S) : MeasurableSet {ω | ask G u σ a ω} := by
    have h := (measurable_pi_apply a).comp (answers_meas G hm u σ)
    simpa [answers] using measurableSet_eq_fun h (measurable_const (a := true))
  obtain ⟨P,hP⟩ := Redirection.compress (μ k N) _ hq (fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨P.map Subtype.val,fun f hf ↦ hP f fun ω z _ _ he ↦ hf ω z (agree_of_ask G he)⟩

lemma table_meas (hm : ∀ t, ObservableRule (G t)) {f : Sample k N → ℝ}
    (hf : ∀ ω z, EqualAnswers G u σ ω z → f ω = f z) : Measurable f := by
  let c := answers G u σ
  let b := fun a ↦ if h : ∃ ω, c ω = a then f h.choose else 0
  have he : f = b ∘ c := by
    funext ω
    have h : ∃ z, c z = c ω := ⟨ω,rfl⟩
    rw [comp_apply,show b (c ω) = f h.choose from dite_eq_left h]
    apply hf
    apply agree_of_ask G
    intro a
    simpa [c,answers] using congrFun h.choose_spec.symm a
  rw [he]
  exact (measurable_of_finite b).comp (answers_meas G hm u σ)

lemma tape_mean (hm : ∀ t, ObservableRule (G t)) {P : Lottery (Sample k N)}
    (hp : TableLaw G u σ P) {T : ℕ} (e : Coord k N (Private k) ↪ Fin T)
    (f : Sample k N → ℝ) (hf : ∀ ω z, EqualAnswers G u σ ω z → f ω = f z) :
    P.mean f = ∫ ω, f (drawBlock e rates ω) ∂tapeLaw T := by
  rw [hp f hf]
  exact (drawBlock_integral e (b := rates) (fun _ ↦ zero_lt_one.trans_le (rates_ge _))
    (table_meas G hm hf)).symm

end Offers

end OnlineMetricMatching.RunningTime
