module

public import OnlineMetricMatching.GuideDerivatives.SignedStop
public import OnlineMetricMatching.GuideDerivatives.WinningColor

/-!
# Selecting the color of the arriving site

Use the entire family of the arriving group in the derivative bound.
The chosen coordinate is the winning color there. Equality of both the
group and the color determines its contribution at the recommended site,
so the finite projection preserves this difference.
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

variable (hk : Space k X) (hn : Valid k u σ N) (v : S → X) (t : ↥(guides k))
  (xs : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)


variable {P : Lottery (Sample k N)}

lemma selected (l : Groups k) (w : Sample k N → Fin (count N l))
    (hw : ∀ c ω, won u σ l c (xs i) ω ↔ w ω = c) :
    (∫ ω, slope u σ t l (w ω) ω (recommendation hk hn v t xs h i ω) -
      slope u σ t l (w ω) ω (xs i) ∂μ k N) ≤ rate k (count N l) * step hk hn v t xs h i := by
  have hm := θ_meas u σ N t
  have hl := θ_lip hk hn t
  have hd := colorTest hn t l
  let m := won u σ (N := N) l
  let g := slope u σ t (N := N) l
  let _ := Auxiliary.metric hk hn t
  exact Integration.winning v xs h rates_ge hm hl i (axis (Private k) N l) m g hd w hw
    (Integration.rate_ge _) (fun _ ↦ le_rfl)

def sameCoin (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (j : ℕ) (x y : X) :=
  group k u σ j y = group k u σ j x ∧ paint k u σ N z j y = paint k u σ N z j x

def gain (u : ℝ) (σ : Offset k) (t : ↥(guides k)) (j : ℕ) (x y : X) (ω : Sample k N) :=
  R j * p k u σ t j x - R j * p k u σ t j y * ind (sameCoin k u σ N (colors ω) j x y)

def family (u : ℝ) (σ : Offset k) (hj : j ∈ Scales.levels k) (x : X) : Groups k :=
  (⟨j,hj⟩,⟨index k u j x,index_class k u j x⟩,decide (cut k u σ j x))

def chosen (hn : Valid k u σ N) (hj : j ∈ Scales.levels k) (x : X) (ω : Sample k N) :
    Fin (count N (family u σ hj x)) :=
  ⟨paint k u σ N (colors ω) j x,paint_lt hn _ (Nat.le_of_lt_succ (mem_range.mp hj)) x⟩

lemma chosen_won (hj : j ∈ Scales.levels k) (x : X) (c : Fin (count N (family u σ hj x)))
    (ω : Sample k N) : won u σ (family u σ hj x) c x ω ↔ chosen hn hj x ω = c :=
  ⟨fun e ↦ Fin.ext e.2,fun e ↦ ⟨rfl,congrArg Fin.val e⟩⟩

lemma chosen_slope (hj : j ∈ Scales.levels k) (x y : X) (ω : Sample k N) :
    slope u σ t (family u σ hj x) (chosen hn hj x ω) ω y -
      slope u σ t (family u σ hj x) (chosen hn hj x ω) ω x = gain u σ t j x y ω := by
  have hy : won u σ (family u σ hj x) (chosen hn hj x ω) y ω ↔
      sameCoin k u σ N (colors ω) j x y := Iff.rfl
  have hx := (chosen_won hn hj x (chosen hn hj x ω) ω).mpr rfl
  unfold slope gain
  rw [show ind (won u σ (family u σ hj x) (chosen hn hj x ω) y ω) =
    ind (sameCoin k u σ N (colors ω) j x y) from congrArg ind (propext hy),
    show ind (won u σ (family u σ hj x) (chosen hn hj x ω) x ω) = 1 by simp [ind,hx]]
  simp only [family]
  ring

lemma gain_bound (hP : Sampled hk hn v P) (hj : j ∈ Scales.levels k) :
    P.mean (fun ω ↦ gain u σ t j (xs i) (recommendation hk hn v t xs h i ω) ω) ≤
      rate k (N j (group k u σ j (xs i))).count * step hk hn v t xs h i := by
  have he := selected hk hn v t xs h i (family u σ hj (xs i)) (chosen hn hj (xs i))
    (chosen_won hn hj (xs i))
  simp_rw [chosen_slope] at he
  rw [hP _ (by
    intro ω ω' ha
    simp only [gain,recommendation,ha.run t xs h,sameCoin,paint,ha.win j hj])]
  exact he

end Competition

end OnlineMetricMatching.SegmentGuides
