module

public import OnlineMetricMatching.GuideDerivatives.GuideCoins
public import OnlineMetricMatching.Redirection.FiniteLotteries

/-!
# A single lottery for all prefix recommendations

Record the winning center at every site and level, and all guide actions
on all feasible histories. Taking representatives of the finite answer
tables preserves the joint law of every observable needed for the signed
stop and winning-color estimates.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}

variable {x y : X}

namespace Competition
variable {t : ↥(guides k)}

variable {S : Type} [Fintype S] {n : ℕ}


abbrev History (X S : Type) [Fintype S] :=
  Σ n : Fin (Fintype.card S + 1), (Fin n.val → X) × Fin n.val × S

abbrev Question (k : ℕ) (X S : Type) [Fintype S] :=
  (↥(Scales.levels k) × X × X) ⊕ (↥(guides k) × History X S)

def response (a : History X S) (g : Rule X S) :=
  g.run a.2.1 (Nat.le_of_lt_succ a.1.isLt) a.2.2.1 = a.2.2.2

variable (hk : Space k X) (hn : Valid k u σ N) (v : S → X)

def action (t : ↥(guides k)) (ω : Sample k N) : Rule X S :=
  let f := θ u σ N t ω
  letI := Auxiliary.metric hk hn t
  Guides.Prefix.select v f

def question : Question k X S → Sample k N → Prop
  | .inl (j,x,y), ω => winner k u σ N (colors ω) j x = y
  | .inr (t,a), ω => response a (action hk hn v t ω)

lemma question_meas (i : Question k X S) : MeasurableSet {ω | question hk hn v i ω} := by
  rcases i with ⟨j,x,y⟩ | ⟨t,a⟩
  · exact measurable_winner (color_meas (k := k) (N := N)) k u σ N j x (· = y)
  have hm := θ_meas u σ N t
  let _ := Auxiliary.metric hk hn t
  have hh := Guides.Prefix.measurable_select v hm (fun g ↦ decide (response a g))
  simpa only [question,action,decide_eq_true_eq] using (measurableSet_eq_fun hh
    (measurable_const (a := true)))

structure Agree (ω ω' : Sample k N) : Prop where
  win : ∀ j ∈ Scales.levels k, ∀ x, winner k u σ N (colors ω) j x = winner k u σ N (colors ω') j x
  run : ∀ t, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    (action hk hn v t ω).run x h = (action hk hn v t ω').run x h

abbrev μ (k : ℕ) (N : Nets X) : Measure (Sample k N) := Integration.law rates

def Sampled (P : Lottery (Sample k N)) :=
  ∀ f : Sample k N → ℝ, (∀ ω ω', Agree hk hn v ω ω' → f ω = f ω') →
    P.mean f = ∫ ω, f ω ∂μ k N

theorem project : ∃ P, Sampled hk hn v P := by
  let _ : IsProbabilityMeasure (μ k N) := Integration.probability rates_ge
  obtain ⟨P,hP⟩ := Redirection.compress (μ k N) (question hk hn v) (question_meas hk hn v)
    (fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  refine ⟨P.map Subtype.val,fun f hf ↦ hP f ?_⟩
  intro ω ω' _ _ he
  apply hf
  constructor
  · intro j hj x
    exact (he (.inl (⟨j,hj⟩,x,winner k u σ N (colors ω') j x))).mpr rfl
  intro t n x h
  funext i
  let a : History X S := ⟨⟨n,Nat.lt_succ_of_le h⟩,x,i,(action hk hn v t ω').run x h i⟩
  exact (he (.inr (t,a))).mpr rfl

def world (ω : Sample k N) : World X S :=
  (colors ω,fun r ↦ action hk hn v
    (if hr : r ∈ guides k then ⟨r,hr⟩ else ⟨1,by simp [guides]⟩) ω)

def recommendation (t : ↥(guides k)) (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    (ω : Sample k N) := v ((action hk hn v t ω).run x h i)

lemma target_world (t : ↥(guides k)) (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    (ω : Sample k N) : target t v x h i (world hk hn v ω) = recommendation hk hn v t x h i ω := by
  simp only [target,world,dite_eq_left t.property,recommendation]

end Competition

end OnlineMetricMatching.SegmentGuides
