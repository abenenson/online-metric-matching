module

public import OnlineMetricMatching.GrowthAndCuts.SegmentNumbers

/-!
# The winning center and its price

Coverage makes the minimum attainable in the site's group. A nearest minimizer
is close to the site even for extreme prices. The winning value changes by at most
the scaled distance inside the group.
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

lemma site_mem (k : ℕ) (u : ℝ) (σ : Offset k) (j : ℕ) (x : X) :
    x ∈ sites k u σ j (group k u σ j x) := mem_filter.mpr ⟨mem_univ _,rfl⟩

omit [Fintype X] in
lemma best_le (z : Colors) (x : X) (hp : p ∈ (N j g).centers) :
    best N z j g x ≤ raw N z j g x p :=
  csInf_le ((N j g).centers.finite_toSet.image _).bddBelow ⟨p,hp,rfl⟩

lemma F_le (z : Colors) (hp : p ∈ (N j (group k u σ j x)).centers) :
    F k u σ N z j x ≤ raw N z j (group k u σ j x) x p := best_le z x hp

lemma winner_spec (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    winner k u σ N z j x ∈ minimizers N z j (group k u σ j x) x ∧
    ∀ p ∈ minimizers N z j (group k u σ j x) x,
      dist x (winner k u σ N z j x) ≤ dist x p := by
  let g := group k u σ j x
  have hm : (minimizers N z j g x).Nonempty := by
    obtain ⟨p,hp,_⟩ := hn.cover j hj g x (site_mem ..)
    obtain ⟨t,ht,hl⟩ := exists_min_image (N j g).centers (raw N z j g x) ⟨p,hp⟩
    refine ⟨t,mem_filter.mpr ⟨ht,le_antisymm ?_ (best_le z x ht)⟩⟩
    unfold best
    refine le_csInf ⟨_,p,hp,rfl⟩ ?_
    rintro _ ⟨q,hq,rfl⟩
    exact hl q hq
  unfold winner nearest
  rw [dite_eq_left hm]
  exact (exists_min_image _ _ hm).choose_spec

lemma winner_mem (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    winner k u σ N z j x ∈ (N j (group k u σ j x)).centers :=
  (mem_filter.mp (winner_spec hn z hj x).1).1

lemma winner_raw (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    raw N z j (group k u σ j x) x (winner k u σ N z j x) = F k u σ N z j x :=
  (mem_filter.mp (winner_spec hn z hj x).1).2

lemma paint_lt (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    paint k u σ N z j x < (N j (group k u σ j x)).count :=
  hn.painted j hj _ _ (winner_mem hn z hj x)

lemma clamp_bounds (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma F_abs (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    |F k u σ N z j x| ≤ 1 := by
  have hp := R_pos j
  apply abs_le.mpr
  constructor
  · rw [← winner_raw hn z hj x,raw]
    apply le_sub_iff_add_le.mpr
    apply le_trans _ (div_nonneg dist_nonneg hp.le)
    rw [neg_add_eq_sub]
    exact sub_nonpos.mpr (clamp_bounds _).2
  obtain ⟨p,hm,hd⟩ := hn.cover j hj _ x (site_mem ..)
  apply (F_le z hm).trans
  unfold raw
  exact (sub_le_self _ (clamp_bounds _).1).trans ((div_le_iff₀ hp).mpr (by linarith))

lemma winner_dist (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k) (x : X) :
    dist x (winner k u σ N z j x) ≤ 2 * R j := by
  apply (div_le_iff₀ (R_pos j)).mp
  have h := (winner_raw hn z hj x).le.trans ((le_abs_self _).trans (F_abs hn z hj x))
  unfold raw at h
  exact (sub_le_iff_le_add.mp h).trans (by
    exact (add_le_add_right (clamp_bounds (z j (group k u σ j x)
      (paint k u σ N z j x))).2 1).trans (by norm_num))

lemma F_sub (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k)
    (hg : group k u σ j x = group k u σ j y) :
    F k u σ N z j x - F k u σ N z j y ≤ dist x y / R j := by
  have hw := winner_mem hn z hj y
  rw [← hg] at hw
  apply (sub_le_sub (F_le z hw) le_rfl).trans
  rw [← winner_raw hn z hj y, ← hg,raw,raw,sub_sub_sub_cancel_right,← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (dist_triangle _ _ _)) (R_pos j).le

lemma F_lip (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k)
    (hg : group k u σ j x = group k u σ j y) :
    |F k u σ N z j x - F k u σ N z j y| ≤ dist x y / R j :=
  abs_sub_le_iff.mpr ⟨F_sub hn z hj hg, by rw [dist_comm]; exact F_sub hn z hj hg.symm⟩

end OnlineMetricMatching.SegmentGuides
