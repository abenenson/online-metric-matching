module

public import OnlineMetricMatching.SplitCompetition.WinningCenter

/-!
# First separation and the bottom split

The cut bit and the winning center refine each node. The preceding center bounds
the diameter, so different winners in the same group use different colors.
At the bottom split the nearest tie rule keeps each site at itself.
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

lemma winner_zero (hk : Space k X) (hn : Valid k u σ N) (z : Colors) (x : X) :
    winner k u σ N z 0 x = x := by
  let g := group k u σ 0 x
  have hx : x ∈ (N 0 g).centers := by
    obtain ⟨t,ht,hd⟩ := hn.cover 0 (Nat.zero_le _) g x (site_mem ..)
    by_cases he : x = t
    · rwa [← he] at ht
    norm_num [R] at hd
    linarith [hk.separated x t he]
  by_contra h
  have hd := hk.separated x _ (Ne.symm h)
  have hc : raw N z 0 g x x ≤ 0 := by
    simpa [raw] using (clamp_bounds (z 0 g ((N 0 g).color x))).1
  have hw : 0 ≤ F k u σ N z 0 x := by
    rw [← winner_raw hn z (Nat.zero_le _) x,raw]
    simp only [R,pow_zero,div_one,sub_nonneg]
    exact (clamp_bounds _).2.trans hd
  have hm := (winner_spec hn z (Nat.zero_le _) x).2 x
    (mem_filter.mpr ⟨hx,le_antisymm (hc.trans hw) (F_le z hx)⟩)
  rw [dist_self] at hm
  linarith

lemma singleton_child (hk : Space k X) (hn : Valid k u σ N) (z : Colors) (x : X) :
    child k u σ N z 0 x = {x} := by
  ext y
  simp only [child,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro h
    have he := congrArg Prod.snd (h 0 (by simp [levels]) le_rfl)
    simpa [label,winner_zero hk hn] using he.symm
  rintro rfl _ _ _
  rfl

lemma node_dist (hk : Space k X) (hn : Valid k u σ N) (z : Colors) (hj : j ≤ L k)
    (h : together k u σ N z j x y) : dist x y ≤ 8 * R j := by
  rcases hj.eq_or_lt with rfl | ht
  · unfold R
    linarith [hk.diam x y,dist_nonneg (x := x) (y := y)]
  have he : winner k u σ N z (j+1) x = winner k u σ N z (j+1) y :=
    congrArg Prod.snd (h (j+1) (by simp [levels,ht]) (by omega))
  have hx := winner_dist hn z ht x
  have hy := winner_dist hn z ht y
  rw [he] at hx
  unfold R at *
  rw [pow_succ] at hx hy
  linarith [dist_triangle_right x y (winner k u σ N z (j+1) y)]

lemma winners_near (hk : Space k X) (hn : Valid k u σ N) (z : Colors)
    (hj : j ≤ L k) (h : together k u σ N z j x y) :
    dist (winner k u σ N z j x) (winner k u σ N z j y) ≤ 12 * R j := by
  have hd := node_dist hk hn z hj h
  have hx' := winner_dist hn z hj x
  have hy' := winner_dist hn z hj y
  linarith [dist_triangle_left (winner k u σ N z j x) y x,
    dist_triangle (winner k u σ N z j x) y (winner k u σ N z j y)]

lemma first_paint_ne (hk : Space k X) (hn : Valid k u σ N)
    (hf : first k u σ N z j x y) (hg : group k u σ j x = group k u σ j y) :
    paint k u σ N z j x ≠ paint k u σ N z j y := by
  have hj : j ≤ L k := by simpa [levels] using hf.1
  have hw : winner k u σ N z j x ≠ winner k u σ N z j y := fun he ↦
    hf.2.2 (Prod.ext hg he)
  have hx := winner_mem hn z hj x
  rw [hg] at hx
  unfold paint
  rw [hg]
  apply hn.distinct j hj _ _ hx _ (winner_mem hn z hj y) hw
  exact (winners_near hk hn z hj hf.2.1).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (R_pos _).le)

/-- Distinct families count as different coins, even for equal color numbers. -/
lemma first_coin_ne (hk : Space k X) (hn : Valid k u σ N)
    (hf : first k u σ N z j x y) :
    (group k u σ j x,paint k u σ N z j x) ≠ (group k u σ j y,paint k u σ N z j y) :=
  fun he ↦ first_paint_ne hk hn hf (congrArg Prod.fst he) (congrArg Prod.snd he)

end OnlineMetricMatching.SegmentGuides
