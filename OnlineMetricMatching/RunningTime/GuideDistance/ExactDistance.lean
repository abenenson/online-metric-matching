module

public import OnlineMetricMatching.RunningTime.GuideDistance.DirectedMaximum

/-!
# Exact evaluation of a guide distance

Fix the direction of subtraction before adding the block maxima. All
optimizers can then be realized by one coin tuple because distinct levels
read disjoint slices, and the stop and correction coordinates are private.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset Real SegmentGuides
open Scales (Space levels L)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j r : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}

namespace Direction

def hinges (k : ℕ) (v : ℝ) := ∑ t ∈ range (hingeCount k), max 0 (v - R t / m k)

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ) (x y : X)

def correction (j : ℕ) := hinges k (p k u σ r j x) - hinges k (p k u σ r j y)

def directed :=
  (∑ j ∈ levels k, R j * (competition k u σ N r j x y +
    max 0 (correction k u σ r x y j))) + max 0 (Z k u σ r x - Z k u σ r y)

variable {k u σ N}

lemma price_sub (hk : Space k X) (N : Nets X) (u : ℝ) (σ : Offset k) (o : Coins) :
    price k u σ N r o x - price k u σ N r o y =
    (∑ j ∈ levels k, R j * (gain k u σ N r j x y o.color +
      correction k u σ r x y j * clamp (o.tilt j))) +
      (Z k u σ r x - Z k u σ r y) * clamp o.stop := by
  unfold price
  rw [add_sub_add_comm,← sum_sub_distrib,sub_mul]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub,add_sub_add_comm,← sub_mul,phi_truncate (p_upper hk u σ r j x).le,
    phi_truncate (p_upper hk u σ r j y).le]
  rfl

lemma endpoint_le (v z : ℝ) : v * clamp z ≤ max 0 v := by
  rcases le_total v 0 with h|h
  · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg h (clamp_bounds z).1)
  exact le_max_of_le_right (mul_le_of_le_one_right h (clamp_bounds z).2)

def endpointCoin (v : ℝ) : ℝ := if v ≤ 0 then 0 else 1

lemma endpoint_eq (v : ℝ) : v * clamp (endpointCoin v) = max 0 v := by
  unfold endpointCoin
  split
  · next h => simp [clamp,max_eq_left h]
  · next h => simp [clamp,max_eq_right (le_of_not_ge h)]

lemma upper (hk : Space k X) (hn : Valid k u σ N) (o : Coins) :
    price k u σ N r o x - price k u σ N r o y ≤ directed k u σ N r x y := by
  rw [price_sub r x y hk]
  apply add_le_add _ (endpoint_le ..)
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (add_le_add ?_
    (endpoint_le ..)) (R_pos j).le
  exact (competition_spec r x y hn (show j ≤ L k by simpa [levels] using hj)).2 ⟨_,rfl⟩

lemma gain_congr (N : Nets X) (u : ℝ) (σ : Offset k) {a b : Colors} (he : a j = b j) :
    gain k u σ N r j x y a = gain k u σ N r j x y b := by
  have hf (v : X) : F k u σ N a j v = F k u σ N b j v := by
    have hr (g : Key) : raw N a j g v = raw N b j g v := by
      funext t
      rw [raw,raw,he]
    simp only [F,best,hr]
  rw [gain,gain,hf,hf]

lemma attain (hk : Space k X) (hn : Valid k u σ N) :
    ∃ o, price k u σ N r o x - price k u σ N r o y = directed k u σ N r x y := by
  have hx (j : ℕ) : ∃ z : Colors, j ∈ levels k →
      gain k u σ N r j x y z = competition k u σ N r j x y := by
    by_cases hj : j ∈ levels k
    · obtain ⟨z,hz⟩ := (competition_spec r x y hn (show j ≤ L k by simpa [levels] using hj)).1
      exact ⟨z,fun _ ↦ hz⟩
    exact ⟨0,fun h ↦ (hj h).elim⟩
  choose z hz using hx
  refine ⟨⟨fun j ↦ z j j,fun j ↦ endpointCoin (correction k u σ r x y j),
    endpointCoin (Z k u σ r x - Z k u σ r y)⟩,?_⟩
  rw [price_sub r x y hk]
  simp only [endpoint_eq,directed]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [gain_congr r x y N u σ (j := j) (a := fun i ↦ z i i) (b := z j) rfl,hz j hj]

end Direction

open Direction

def exactGuideDist (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ) (x y : X) :=
  dist x y + max (directed k u σ N r x y) (directed k u σ N r y x)

theorem exactGuideDist_eq (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) (x y : X) :
    exactGuideDist k u σ N r x y = guideDist k u σ N r x y := by
  unfold exactGuideDist guideDist
  congr 1
  let S := Set.range fun o ↦ |price k u σ N r o x - price k u σ N r o y|
  have hu : ∀ t ∈ S, t ≤ max (directed k u σ N r x y) (directed k u σ N r y x) := by
    rintro _ ⟨o,rfl⟩
    exact abs_sub_le_iff.mpr ⟨le_max_of_le_left (upper r x y hk hn o),
      le_max_of_le_right (upper r y x hk hn o)⟩
  have hb : BddAbove S := ⟨_,hu⟩
  apply le_antisymm _ (csSup_le (show S.Nonempty from ⟨_,⟨0,0,0⟩,rfl⟩) hu)
  obtain ⟨o,ho⟩ := Direction.attain r x y hk hn
  obtain ⟨w,hw⟩ := Direction.attain r y x hk hn
  rw [← ho,← hw]
  exact max_le ((le_abs_self _).trans (le_csSup hb ⟨o,rfl⟩))
    ((le_abs_self _).trans (le_csSup hb ⟨w,abs_sub_comm ..⟩))

end OnlineMetricMatching.RunningTime
