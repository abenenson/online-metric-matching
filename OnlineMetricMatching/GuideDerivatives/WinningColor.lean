module

public import OnlineMetricMatching.GuideDerivatives.PriceLines

/-!
# The selected color and its price slope

Fixing the family at the arriving site makes every other group constant
on a color line. Within the family the same knot determines both the
downward bend of the price and the upper interval where the color wins.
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


open Guides (Axis)
variable {l : Groups k}

def won (u : ℝ) (σ : Offset k) (l : Groups k) (c : Fin (count N l)) (x : X)
    (ω : Sample k N) : Prop :=
  group k u σ l.1 x = groupKey l ∧ paint k u σ N (colors ω) l.1 x = c.val

def slope (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (l : Groups k) (c : Fin (count N l))
    (ω : Sample k N) (x : X) :=
  -(R l.1 * p k u σ t l.1 x) * ind (won u σ l c x ω)

lemma won_meas (u : ℝ) (σ : Offset k) (l : Groups k) (c : Fin (count N l)) (x : X) :
    MeasurableSet {ω | won u σ l c x ω} := by
  by_cases h : group k u σ l.1 x = groupKey l
  · simp only [won,h,true_and]
    exact measurableSet_eq_fun (measurable_paint (color_meas (k := k) (N := N)) k u σ N l.1 x)
      measurable_const
  simp [won,h]

lemma color_profile (hn : Valid k u σ N) (t : ↥(guides k)) (l : Groups k)
    (c : Fin (count N l)) (ω : Sample k N) (x : X) :
    ∃ a b : ℝ, (∀ z, θ u σ N t (update ω (axis (Private k) N l c) z) x =
      b - R l.1 * p k u σ t l.1 x * max 0 (clamp z - a)) ∧
      ∀ z ∈ Set.Ioo (0:ℝ) 1, z ≠ a →
        (won u σ l c x (update ω (axis (Private k) N l c) z) ↔ a < z) := by
  obtain ⟨b,hb⟩ := color_line u σ t l c ω x
  have hj : l.1.val ≤ L k := Nat.le_of_lt_succ (mem_range.mp l.1.property)
  by_cases hg : group k u σ l.1 x = groupKey l
  · obtain ⟨a,B,hf,hp⟩ := winning_interval hn (colors ω) hj x c
    rw [hg] at hf hp
    refine ⟨a,b + R l.1 * p k u σ t l.1 x * B,fun z ↦ ?_,fun z hz he ↦ ?_⟩
    · rw [hb,hf]
      ring
    rw [won,color_update,hg,eq_self,true_and]
    exact hp z ⟨hz.1.le,hz.2.le⟩ he
  refine ⟨1,b + R l.1 * p k u σ t l.1 x * F k u σ N (colors ω) l.1 x,
    fun z ↦ ?_,fun z hz _ ↦ by simp [won,hg,hz.2.not_gt]⟩
  rw [hb,max_eq_left (sub_nonpos.mpr (clamp_bounds z).2),mul_zero,sub_zero]
  have hh : raw N (recolor (colors ω) l.1 (groupKey l) c z) l.1 (group k u σ l.1 x) x =
      raw N (colors ω) l.1 (group k u σ l.1 x) x := by
    funext y
    simp [raw,recolor,hg]
  rw [F,F,best,best,hh]

def colorTest (hn : Valid k u σ N) (t : ↥(guides k)) (l : Groups k) (c : Fin (count N l)) :
    Integration.Test (axis (Private k) N l c) (θ u σ N t) (won u σ l c) (slope u σ t l c) := by
  choose a b hb ha using color_profile hn t l c
  refine ⟨fun x ω ↦ clamp (a ω x),?_,?_,won_meas u σ l c,?_,fun _ _ ↦ clamp_bounds _⟩
  · intro ω x
    refine ⟨⟨b ω x,0,-(R l.1 * p k u σ t l.1 x),a ω x⟩,fun z ↦ ?_,fun z hz he ↦ ?_⟩
    · rw [hb]
      simp [Axis.Profile.val,Axis.Profile.clip,clamp,sub_eq_add_neg]
    change z ≠ a ω x at he
    simp only [slope,ind,ha ω x z hz he,Axis.Profile.slope,zero_add]
    split <;> simp
  · intro x
    refine ⟨Measurable.const_mul ?_ _, |-(R l.1 * p k u σ t l.1 x)|,fun ω ↦ ?_⟩
    · exact Measurable.ite (won_meas u σ l c x) measurable_const measurable_const
    unfold slope ind
    split <;> simp
    positivity
  intro x ω
  filter_upwards [volume.ae_ne (a ω x)] with z he hz
  change won u σ l c x (update ω _ z) ↔ _
  rw [ha ω x z hz he]
  simp [clamp,max_lt_iff,min_lt_iff,hz.1,hz.2.not_gt]

end Competition

end OnlineMetricMatching.SegmentGuides
