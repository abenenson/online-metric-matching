module

public import OnlineMetricMatching.RunningTime.UniformCoins.UniqueWinner

/-!
# Simultaneous uniqueness for adaptive geometries

There are only finitely many positions, palette sizes and possible
score differences. Exclude their exact coincidences once. The remaining
tapes give unique minimizers for every threshold and offset, even if the
nets and coordinate injections depend on those choices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open Competition

variable {X : Type} [MetricSpace X] [Fintype X] {k t : ℕ} {B : Family k X}

theorem unique_centers_all (hv : ∀ u σ, Valid k u σ (B u σ))
    (hb : ∀ u σ (g : Groups k), count (B u σ) g ≤ k) (D : Layout B t) :
    ∀ᵐ s ∂tapeLaw t, ∀ u σ, UniqueCenters k u σ (B u σ)
      (colors (drawBlock (D.guides u σ) rates s)) := by
  have ht : ∀ᵐ s ∂tapeLaw t, ∀ n : Fin (k+1), ∀ j : ↥(levels k),
      ∀ x p q : X, ∀ i l : Fin t, i ≠ l →
      dist x p / R j - clamp (uniformToCoin (rate k n) (s i)) ≠
      dist x q / R j - clamp (uniformToCoin (rate k n) (s l)) := by
    simp only [ae_all_iff]
    intro n j x p q i l he
    have hn : 0 < rate k n := zero_lt_one.trans_le (Integration.rate_ge _)
    let e := Embedding.refl (Fin t)
    have hm := drawBlock_law e (b := fun _ ↦ rate k n) (fun _ ↦ hn)
    exact hm.quasiMeasurePreserving.ae
      (score_ne (b := fun _ ↦ rate k n) (fun _ ↦ hn) he (dist x p / R j) (dist x q / R j))
  filter_upwards [ht] with s hs
  intro u σ
  let N := B u σ
  let hn := hv u σ
  let e := D.guides u σ
  let ω := drawBlock e rates s
  intro j hj x p hp
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hr := R_pos j
  have hq := winner_mem hn (colors ω) h x
  have he : raw N (colors ω) j (group k u σ j x) x p = F k u σ N (colors ω) j x :=
    (mem_filter.mp hp).2
  have hd : dist x p ≤ 2 * R j := by
    apply (div_le_iff₀ hr).mp
    have ha := he.le.trans ((le_abs_self _).trans (F_abs hn _ h x))
    unfold raw at ha
    exact (sub_le_iff_le_add.mp ha).trans
      ((add_le_add_right (clamp_bounds _).2 1).trans (by norm_num))
  by_contra hne
  have hl : dist p (winner k u σ N (colors ω) j x) ≤ 16 * R j :=
    (dist_triangle_left _ _ x).trans (by linarith [winner_dist hn (colors ω) h x])
  let g := family u σ hj x
  let a : Fin (count N g) := ⟨_,hn.painted j h _ p (mem_filter.mp hp).1⟩
  let b : Fin (count N g) := ⟨_,hn.painted j h _ _ hq⟩
  have hab : a ≠ b := fun he ↦ hn.distinct j h _ p (mem_filter.mp hp).1 _ hq hne hl
    (congrArg Fin.val he)
  have h₁ := hs ⟨count N g,Nat.lt_succ_of_le (hb u σ g)⟩ ⟨j,hj⟩ x p
    (winner k u σ N (colors ω) j x) _ _ (e.injective.ne ((axis (Private k) N g).injective.ne hab))
  have h₂ : dist x p / R j - clamp (colors ω g.1 (groupKey g) a) =
      dist x (winner k u σ N (colors ω) j x) / R j - clamp (colors ω g.1 (groupKey g) b) :=
    he.trans (winner_raw hn _ h x).symm
  rw [color_val,color_val] at h₂
  exact h₁ h₂

end OnlineMetricMatching.RunningTime
