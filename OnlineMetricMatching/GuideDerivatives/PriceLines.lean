module

public import OnlineMetricMatching.GuideDerivatives.GuideCoins
public import OnlineMetricMatching.SplitCompetition.WinningInterval

/-!
# Reading a single price coordinate

Extract the one affected summand of the price while keeping all other
levels fixed. This gives the two linear private lines and reduces the
shared color line to a single competition.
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


def term (u : ℝ) (σ : Offset k) (N : Nets X) (t : ↥(guides k)) (ω : Sample k N) (x : X)
    (j : ℕ) := R j * (p k u σ t j x * F k u σ N (colors ω) j x +
      Phi k (p k u σ t j x) * clamp ((coins t ω).tilt j))

lemma isolate (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (ω : Sample k N) (x : X)
    (hj : j ∈ Scales.levels k) (d : Coord k N (Private k))
    (hs : ∀ z, (coins t (update ω d z)).stop = (coins t ω).stop)
    (he : ∀ z i, i ∈ Scales.levels k → i ≠ j →
      term u σ N t (update ω d z) x i = term u σ N t ω x i) :
    ∃ b, ∀ z, θ u σ N t (update ω d z) x = b + term u σ N t (update ω d z) x j := by
  refine ⟨(∑ i ∈ (Scales.levels k).erase j, term u σ N t ω x i) +
    Z k u σ t x * clamp (coins t ω).stop,fun z ↦ ?_⟩
  change (∑ i ∈ Scales.levels k, term u σ N t (update ω d z) x i) +
    Z k u σ t x * clamp (coins t (update ω d z)).stop = _
  rw [hs,← sum_erase_add _ _ hj,add_right_comm]
  have hh := sum_congr (rfl : (Scales.levels k).erase j = _) (fun i hi ↦
    he z i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  rw [hh]

lemma stop_line (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (ω : Sample k N) (x : X) :
    ∃ b, ∀ z, θ u σ N t (update ω (.inr (t,none)) z) x =
      b + Z k u σ t x * clamp z := by
  refine ⟨∑ i ∈ Scales.levels k, term u σ N t ω x i,fun z ↦ ?_⟩
  simp only [θ,price,term,coins,private_update,update_self]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  simp [hi]

lemma tilt_line (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (hj : j ∈ Scales.levels k)
    (ω : Sample k N) (x : X) :
    ∃ b, ∀ z, θ u σ N t (update ω (.inr (t,some ⟨j,hj⟩)) z) x =
      b + R j * Phi k (p k u σ t j x) * clamp z := by
  obtain ⟨b,hb⟩ := isolate u σ t ω x hj (.inr (t,some ⟨j,hj⟩))
    (by simp [coins]) (by
      intro z i hi hne
      have h : (⟨i,hi⟩ : ↥(Scales.levels k)) ≠ ⟨j,hj⟩ := fun e ↦ hne (congrArg Subtype.val e)
      simp [term,coins,hi,private_update,h])
  refine ⟨b + R j * (p k u σ t j x * F k u σ N (colors ω) j x),fun z ↦ ?_⟩
  simp only [hb,term,coins,private_update,dite_eq_left hj,update_self]
  ring

lemma color_line (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (l : Groups k)
    (c : Fin (count N l)) (ω : Sample k N) (x : X) :
    ∃ b, ∀ z, θ u σ N t (update ω (axis (Private k) N l c) z) x =
      b + R l.1 * p k u σ t l.1 x *
        F k u σ N (recolor (colors ω) l.1 (groupKey l) c z) l.1 x := by
  obtain ⟨b,hb⟩ := isolate u σ t ω x l.1.property (axis (Private k) N l c)
    (by simp [coins,axis]) (by
      intro z i hi hne
      simp only [term,coins,color_update,dite_eq_left hi]
      have he : ∀ f : Key → ℕ → ℝ, raw N (update (colors ω) l.1 f) i
          (group k u σ i x) x = raw N (colors ω) i (group k u σ i x) x := by
        intro f
        funext y
        simp [raw,hne]
      simp [F,best,he,axis])
  refine ⟨b + R l.1 * (Phi k (p k u σ t l.1 x) * clamp ((coins t ω).tilt l.1)),fun z ↦ ?_⟩
  simp only [hb,term,coins,color_update,dite_eq_left l.1.property,recolor]
  simp [axis]
  ring

end Competition

end OnlineMetricMatching.SegmentGuides
