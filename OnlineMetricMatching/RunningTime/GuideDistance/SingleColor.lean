module

public import OnlineMetricMatching.GuideCosts.HingeWeights
public import OnlineMetricMatching.SplitCompetition.WinningInterval

/-!
# The directed maximum for one subtracted center

Only the coin of the subtracted center can help the directed difference.
Two scans of the first net, with that coin at zero and one, determine
the clipped breakpoint even when a color is unused or the groups differ.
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

def single (j : ℕ) (g : Key) (c : ℕ) (t : ℝ) : Colors :=
  fun i a b ↦ if i = j ∧ a = g ∧ b = c then t else 0

def scan (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (j : ℕ) (x : X)
    (g : Key) (c : ℕ) (t : ℝ) : ℝ :=
  let h := group k u σ j x
  let S := (N j h).centers
  if hs : S.Nonempty then S.inf' hs fun a ↦
    dist x a / R j - if h = g ∧ (N j h).color a = c then t else 0
  else 0

lemma scan_eq (hn : Valid k u σ N) (hj : j ≤ L k) (x : X) (g : Key) (c : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    scan k u σ N j x g c t = F k u σ N (single j g c t) j x := by
  let z := single j g c t
  have hw := winner_mem hn z hj x
  have he (a : X) : raw N z j (group k u σ j x) x a = dist x a / R j -
      if group k u σ j x = g ∧ (N j (group k u σ j x)).color a = c then t else 0 := by
    simp only [raw,z,single,true_and]
    split <;> simp [Tree.Plan.clamp_eq ht,show clamp 0 = 0 by norm_num [clamp]]
  simp only [scan,dite_eq_left (show (N j (group k u σ j x)).centers.Nonempty from ⟨_,hw⟩)]
  apply le_antisymm
  · apply (Finset.inf'_le _ hw).trans
    rw [← he,winner_raw hn z hj x]

  exact Finset.le_inf' _ _ fun a ha ↦ (F_le z ha).trans_eq (he a)

lemma compare (hn : Valid k u σ N) (hj : j ≤ L k) (x : X) (g : Key) (c : ℕ)
    (z : Colors) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : clamp (z j g c) = t) :
    F k u σ N z j x ≤ scan k u σ N j x g c t := by
  rw [scan_eq hn hj x g c ht]
  let w := single j g c t
  apply (F_le z (winner_mem hn w hj x)).trans
  rw [← winner_raw hn w hj x,raw,raw]
  apply sub_le_sub le_rfl
  simp only [w,single,true_and]
  split
  · next h => rw [h.2,h.1,hz,Tree.Plan.clamp_eq ht]
  rw [show clamp 0 = 0 by norm_num [clamp]]
  exact (clamp_bounds _).1

lemma scan_shape (hn : Valid k u σ N) (hj : j ≤ L k) (x : X) (g : Key) (c : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let f := scan k u σ N j x g c
    f t = min (f 0) (f 1 + 1 - t) := by
  let f := scan k u σ N j x g c
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have comp {s v : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      f s ≤ f v + if group k u σ j x = g ∧
        (N j (group k u σ j x)).color (winner k u σ N (single j g c v) j x) = c then v - s else 0 := by
    unfold f
    rw [scan_eq hn hj x g c hs,scan_eq hn hj x g c hv]
    apply (F_le _ (winner_mem hn (single j g c v) hj x)).trans
    rw [← winner_raw hn (single j g c v) hj x,raw,raw]
    simp only [single,true_and]
    split
    · rw [Tree.Plan.clamp_eq hs,Tree.Plan.clamp_eq hv]; linarith
    · rw [add_zero]
  change f t = _
  apply le_antisymm
  · apply le_min
    · apply (comp ht h0).trans
      split <;> linarith [ht.1]
    apply (comp ht h1).trans
    split <;> linarith [ht.2]
  have hx := comp h0 ht
  have hy := comp h1 ht
  split at hx
  · next h => rw [ite_eq_left h] at hy; exact min_le_of_right_le (by linarith)
  exact min_le_of_left_le (by linarith)

end Direction

end OnlineMetricMatching.RunningTime
