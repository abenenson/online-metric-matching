module

public import OnlineMetricMatching.SplitCompetition.WinningCenter

/-!
# Measurability of prices and labels

Each shifted distance reads one coordinate. Measurability of the finite
minimum and all fibers of its minimizer set lets us use the same tie rule
for every price realization without assumptions on the site's sigma algebra.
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


variable {Ω : Type} [MeasurableSpace Ω] {Z : Ω → Colors}

omit [Fintype X] in
lemma measurable_raw (h : ∀ j g c, Measurable fun ω ↦ Z ω j g c)
    (N : Nets X) (j : ℕ) (g : Key) (x p : X) :
    Measurable fun ω ↦ raw N (Z ω) j g x p := by
  unfold raw clamp
  exact measurable_const.sub (measurable_const.max (measurable_const.min (h _ _ _)))

lemma measurable_F (h : ∀ j g c, Measurable fun ω ↦ Z ω j g c)
    (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (j : ℕ) (x : X) :
    Measurable fun ω ↦ F k u σ N (Z ω) j x := by
  simp only [F,best,Set.image_eq_range]
  change Measurable fun ω ↦ ⨅ p : ((N j (group k u σ j x)).centers : Set X),
    raw N (Z ω) j (group k u σ j x) x p
  exact Measurable.iInf fun p ↦ measurable_raw h N j _ x p

lemma measurable_winner (h : ∀ j g c, Measurable fun ω ↦ Z ω j g c)
    (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (j : ℕ) (x : X) (P : X → Prop) :
    MeasurableSet {ω | P (winner k u σ N (Z ω) j x)} := by
  let g := group k u σ j x
  let A := fun ω ↦ minimizers N (Z ω) j g x
  have hm (p : X) : MeasurableSet {ω | p ∈ A ω} := by
    by_cases hp : p ∈ (N j g).centers
    · simp only [A,minimizers,mem_filter,hp,true_and]
      exact measurableSet_eq_fun (measurable_raw h N j g x p) (measurable_F h k u σ N j x)
    simp [A,minimizers,hp]
  have ht (S : Finset X) : MeasurableSet {ω | A ω = S} := by
    simp only [Finset.ext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro p
    by_cases hp : p ∈ S
    · simpa [hp] using hm p
    simp only [hp,iff_false]
    exact (hm p).compl
  have he : {ω | P (winner k u σ N (Z ω) j x)} =
      ⋃ S : Finset X, {ω | A ω = S ∧ P (nearest S x)} := by
    ext ω
    simp [winner,A,g]
  rw [he]
  apply MeasurableSet.iUnion
  intro S
  by_cases hs : P (nearest S x)
  · simpa [hs] using ht S
  simp [hs]

lemma measurable_label (h : ∀ j g c, Measurable fun ω ↦ Z ω j g c)
    (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (j : ℕ) (x : X) (P : Key × X → Prop) :
    MeasurableSet {ω | P (label k u σ N (Z ω) j x)} :=
  measurable_winner h k u σ N j x (fun p ↦ P (group k u σ j x,p))

lemma measurable_paint (h : ∀ j g c, Measurable fun ω ↦ Z ω j g c)
    (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (j : ℕ) (x : X) :
    Measurable fun ω ↦ paint k u σ N (Z ω) j x :=
  fun S _ ↦ measurable_winner h k u σ N j x (fun p ↦ (N j (group k u σ j x)).color p ∈ S)

end OnlineMetricMatching.SegmentGuides
