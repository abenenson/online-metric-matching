module

public import OnlineMetricMatching.SplitCompetition.WinningCenter

/-!
# One color wins on an upper interval

Comparing with the winners at both ends of a coordinate line determines the
price everywhere on the line, including the case of an unused color. At a
strict comparison the color of every minimizer is determined. The integration
argument in `GuideDerivatives/SelectedDerivative.lean` uses this interval.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]
variable {k b i j r c l : ℕ} {x y : X} {u : ℝ} {σ : Offset k}

variable {N : Nets X} {z : Colors} {g : Key} {p : X}

open Function (update)

def recolor (ω : Colors) (j : ℕ) (g : Key) (c : ℕ) (t : ℝ) : Colors :=
  update ω j (update (ω j) g (update (ω j g) c t))

lemma winning_interval (hn : Valid k u σ N) (ω : Colors) (hj : j ≤ L k) (x : X) (c : ℕ) :
    ∃ knot B : ℝ,
      (∀ t, F k u σ N (recolor ω j (group k u σ j x) c t) j x =
        B - max 0 (clamp t - knot)) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, t ≠ knot →
        (paint k u σ N (recolor ω j (group k u σ j x) c t) j x = c ↔ knot < t) := by
  let g := group k u σ j x
  let Z := recolor ω j g c
  let f := fun t ↦ F k u σ N (Z t) j x
  let p := fun t ↦ paint k u σ N (Z t) j x
  have comp (s t : ℝ) : f s ≤ f t + if p t = c then clamp t - clamp s else 0 := by
    apply (F_le (Z s) (winner_mem hn (Z t) hj x)).trans
    unfold f
    rw [← winner_raw hn (Z t) hj x,raw,raw]
    change dist x _ / R j - clamp (Z s j g (p t)) ≤
      dist x _ / R j - clamp (Z t j g (p t)) + _
    by_cases h : p t = c
    · simp [Z,recolor,h]
    simp [Z,recolor,h]
  have c₀ : clamp 0 = 0 := by norm_num [clamp]
  have c₁ : clamp 1 = 1 := by norm_num [clamp]
  let a := f 1 + 1
  let b := f 0
  have cases (t : ℝ) :
      f t ≤ b ∧ f t ≤ a - clamp t ∧
      (p t = c → f t = a - clamp t) ∧ (p t ≠ c → f t = b) := by
    obtain ⟨hl,hu⟩ := clamp_bounds t
    have hs : f t ≤ b := by
      apply (comp t 0).trans
      unfold b
      rw [c₀]
      split <;> linarith
    have ht : f t ≤ a - clamp t := by
      apply (comp t 1).trans
      unfold a
      rw [c₁]
      split <;> linarith
    refine ⟨hs,ht,fun h ↦ le_antisymm ht ?_,fun h ↦ le_antisymm hs ?_⟩
    · have he := comp 1 t
      rw [ite_eq_left h,c₁] at he
      unfold a
      linarith
    simpa [h,b] using comp 0 t
  refine ⟨a - b,b,?_,?_⟩
  · intro t
    change f t = _
    obtain ⟨hs,ht,h₁,h₂⟩ := cases t
    by_cases h : p t = c
    · rw [h₁ h,max_eq_right (by linarith [h₁ h])]
      ring
    rw [h₂ h,max_eq_left (by linarith [h₂ h]),sub_zero]
  intro t ht he
  obtain ⟨hs,hu,h₁,h₂⟩ := cases t
  rw [Tree.Plan.clamp_eq ht] at hu h₁
  change p t = c ↔ _
  constructor
  · intro h
    exact lt_of_le_of_ne (by linarith [h₁ h]) (Ne.symm he)
  intro h
  by_contra hc
  linarith [h₂ hc]

end OnlineMetricMatching.SegmentGuides
