module

public import OnlineMetricMatching.GuideDerivatives.SelectedDerivative
public import OnlineMetricMatching.GuideDerivatives.EndpointMass
public import OnlineMetricMatching.GrowthAndCuts.DyadicClasses
public import OnlineMetricMatching.GuideCosts.SegmentCharges

/-!
# One shared family per level and group

The product supplies all colors at each group. A separate finite index
permits additional single coordinates without changing the projection
to colors. The sum of endpoint densities counts each group only once.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}


namespace Competition
open Integration (rate_ge rate_end)
abbrev Groups (k : ℕ) := ↥(Scales.levels k) × ↥(classes k) × Bool
abbrev groupKey (l : Groups k) : Key := (l.2.1.val,l.2.2)
abbrev count (N : Nets X) (l : Groups k) := (N l.1 (groupKey l)).count
abbrev ColorIndex (k : ℕ) (N : Nets X) := Σ l : Groups k, Fin (count N l)
abbrev Coord (k : ℕ) (N : Nets X) (δ : Type) := ColorIndex k N ⊕ δ
abbrev Draw (k : ℕ) (N : Nets X) (δ : Type) := Coord k N δ → ℝ
variable {δ : Type}

def sizes : Coord k N δ → ℕ
  | .inl v => count N v.1
  | .inr _ => 1

def rates (l : Coord k N δ) := rate k (sizes l)
omit [MetricSpace X] [Fintype X] in
lemma rates_ge (l : Coord k N δ) : 1 ≤ rates l := rate_ge _

def axis (δ : Type) (N : Nets X) (l : Groups k) : Fin (count N l) ↪ Coord k N δ :=
  ⟨fun t ↦ .inl ⟨l,t⟩, fun _ _ h ↦ by simpa using h⟩

def colors (ω : Draw k N δ) (j : ℕ) (g : Key) (t : ℕ) :=
  if hj : j ∈ Scales.levels k then if hg : g.1 ∈ classes k then
    if ht : t < (N j g).count then
      ω (.inl ⟨(⟨j,hj⟩,⟨g.1,hg⟩,g.2),⟨t,ht⟩⟩) else 0 else 0 else 0

omit [MetricSpace X] [Fintype X] in
lemma colors_meas : Measurable (colors (k := k) (N := N) (δ := δ)) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro g
  apply Measurable.of_eval
  intro t
  unfold colors
  split_ifs <;> first | exact measurable_const | exact measurable_pi_apply _

omit [MetricSpace X] [Fintype X] in
lemma color_val (ω : Draw k N δ) (l : Groups k) (t : Fin (count N l)) :
    colors ω l.1 (groupKey l) t = ω (axis δ N l t) := by
  rw [colors,dite_eq_left l.1.property,dite_eq_left (show (groupKey l).1 ∈ classes k from l.2.1.property),
    dite_eq_left (show t.val < (N l.1 (groupKey l)).count from t.isLt)]
  rfl

omit [MetricSpace X] [Fintype X] in
lemma private_update [DecidableEq δ] (ω : Draw k N δ) (d : δ) (t : ℝ) :
    colors (update ω (.inr d) t) = colors ω := by
  funext j g i
  unfold colors
  split_ifs <;> simp

omit [MetricSpace X] [Fintype X] in
lemma color_update [DecidableEq δ] (ω : Draw k N δ) (l : Groups k) (a : Fin (count N l)) (t : ℝ) :
    colors (update ω (axis δ N l a) t) =
      update (colors ω) l.1 (update (colors ω l.1) (groupKey l)
        (update (colors ω l.1 (groupKey l)) a t)) := by
  funext j g i
  by_cases hj : j = l.1.val
  · subst j
    rw [update_self]
    by_cases hg : g = groupKey l
    · subst g
      rw [update_self]
      by_cases hi : i = a.val
      · subst i
        rw [color_val,update_self,update_self]
      rw [update_of_ne hi]
      unfold colors
      split_ifs <;> try rfl
      apply update_of_ne
      intro he
      exact hi (show _ from congrArg (fun d : Coord k N δ ↦ d.elim (fun h : ColorIndex k N ↦ (h.2.val : ℕ)) (fun _ ↦ 0)) he)
    rw [update_of_ne hg]
    unfold colors
    split_ifs <;> try rfl
    apply update_of_ne
    intro he
    exact hg (show _ from congrArg (fun d : Coord k N δ ↦ d.elim (fun h : ColorIndex k N ↦ groupKey h.1) (fun _ ↦ g)) he)
  rw [update_of_ne hj]
  unfold colors
  split_ifs <;> try rfl
  apply update_of_ne
  intro he
  exact hj (show _ from congrArg (fun d : Coord k N δ ↦ d.elim (fun h : ColorIndex k N ↦ h.1.1.val) (fun _ ↦ 0)) he)

end Competition

end OnlineMetricMatching.SegmentGuides
