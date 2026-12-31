module

public import OnlineMetricMatching.RunningTime.GuideDistance.SingleColor

/-!
# Maximizing a directed competition difference

For each center at the second site, subtract its line without imposing a
winning constraint. On the first interval the resulting function is
nondecreasing. On the second it is affine. The maximum over all centers
therefore needs only the breakpoint and the right endpoint per center.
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

def peak (A B d l h : ℝ) :=
  max (A * l - B * (d - (h + 1 - l))) (A * h - B * (d - 1))

lemma peak_spec {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (d : ℝ)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, f t = min (f 0) (f 1 + 1 - t)) :
    IsGreatest ((fun t ↦ A * f t - B * (d-t)) '' Set.Icc (0:ℝ) 1)
      (peak A B d (f 0) (f 1)) := by
  let b := f 1 + 1 - f 0
  have h0 := (hf 0 ⟨le_rfl,zero_le_one⟩).le.trans (min_le_right ..)
  have h1 := (hf 1 ⟨zero_le_one,le_rfl⟩).le.trans (min_le_left ..)
  have h : b ∈ Set.Icc (0:ℝ) 1 := by unfold b; constructor <;> linarith
  refine ⟨?_,?_⟩
  · unfold peak
    rcases le_total (A * f 0 - B * (d-b)) (A * f 1 - B * (d-1)) with hl|hl
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,(max_eq_right hl).symm⟩
    refine ⟨b,h,?_⟩
    dsimp only
    rw [hf b h,min_eq_left (by unfold b; linarith)]
    exact (max_eq_left hl).symm
  rintro _ ⟨t,ht,rfl⟩
  dsimp only
  have ht' := (hf t ht).le.trans (min_le_right ..)
  rcases le_total t b with hl|hl
  · apply le_max_of_le_left
    exact sub_le_sub (mul_le_mul_of_nonneg_left ((hf t ht).le.trans (min_le_left ..)) ha)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl d) hb)
  rcases le_total A B with he|he
  · apply le_max_of_le_right
    linarith [mul_le_mul_of_nonneg_left ht' ha,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht.2)]
  apply le_max_of_le_left
  unfold b at hl
  linarith [mul_le_mul_of_nonneg_left ht' ha,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)]

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r j : ℕ) (x y : X)

def offer (a : X) :=
  let g := group k u σ j y
  let f := scan k u σ N j x g ((N j g).color a)
  peak (p k u σ r j x) (p k u σ r j y) (dist y a / R j) (f 0) (f 1)

def competition :=
  let S := (N j (group k u σ j y)).centers
  if h : S.Nonempty then S.sup' h (offer k u σ N r j x y) else 0

def gain (z : Colors) :=
  p k u σ r j x * F k u σ N z j x - p k u σ r j y * F k u σ N z j y

variable {k u σ N j}

lemma offer_spec (hn : Valid k u σ N) (hj : j ≤ L k) (a : X) :
    let g := group k u σ j y
    let f := scan k u σ N j x g ((N j g).color a)
    IsGreatest ((fun t ↦ p k u σ r j x * f t - p k u σ r j y * (dist y a / R j - t)) ''
      Set.Icc (0:ℝ) 1) (offer k u σ N r j x y a) := by
  exact peak_spec (p_pos ..).le (p_pos ..).le _ (fun _ ht ↦ scan_shape hn hj x _ _ ht)

lemma competition_spec (hn : Valid k u σ N) (hj : j ≤ L k) :
    IsGreatest (Set.range (gain k u σ N r j x y)) (competition k u σ N r j x y) := by
  let g := group k u σ j y
  have h : (N j g).centers.Nonempty := ⟨_,winner_mem hn 0 hj y⟩
  simp only [competition]
  rw [dite_eq_left h]
  have bound (z : Colors) :
      gain k u σ N r j x y z ≤ (N j g).centers.sup' h (offer k u σ N r j x y) := by
    let a := winner k u σ N z j y
    apply le_trans _ (le_sup' (offer k u σ N r j x y) (winner_mem hn z hj y))
    let c := (N j g).color a
    have ht := clamp_bounds (z j g c)
    apply le_trans _ ((offer_spec r x y hn hj a).2 (Set.mem_image_of_mem _ ht))
    unfold gain
    rw [← winner_raw hn z hj y]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (compare hn hj x g c z ht rfl) (p_pos ..).le)
      le_rfl
  refine ⟨?_,by rintro _ ⟨z,rfl⟩; exact bound z⟩
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup' h (offer k u σ N r j x y)
  obtain ⟨t,ht,hv⟩ := (offer_spec r x y hn hj a).1
  let c := (N j g).color a
  let z := single j g c t
  refine ⟨z,le_antisymm (bound z) ?_⟩
  rw [he,← hv]
  dsimp only
  rw [scan_eq hn hj x g c ht]
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (p_pos ..).le
  apply (F_le z ha).trans
  simp [raw,z,single,g,c,Tree.Plan.clamp_eq ht]

end Direction

end OnlineMetricMatching.RunningTime
