module

public import OnlineMetricMatching.GuideCosts.ProtectingIntervals

/-!
# Agreement above changed protecting intervals

A protecting interval reaching above the largest changed end is shared.
Consequently all higher free positions agree, determining both the cut
and the segment number. Thus the disagreement bound holds for every residue.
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


lemma protects_transfer (h : influence k u x y < R c) (hp : protects k u c x) :
    protects k u c y := by
  obtain ⟨j,hj,ha,hq,ht⟩ := hp
  have he : a k u j x = a k u j y := by
    by_contra hd
    exact h.not_ge ((R_mono.monotone ht).trans (le_influence hj hd ha))
  exact ⟨j,hj,he ▸ ha,hq,by rwa [top,← index_eq he]⟩

lemma free_above (h : influence k u x y < R c) :
    c ∈ free k u x ↔ c ∈ free k u y := by
  have hh : influence k u y x < R c := by rwa [influence_symm]
  simp only [free,mem_filter]
  exact and_congr_right fun _ ↦ not_congr ⟨protects_transfer h,protects_transfer hh⟩

lemma count_agree (h : ∀ c, j ≤ c → (c ∈ free k u x ↔ c ∈ free k u y))
    (hi : j-1 ≤ i) : count k u i x = count k u i y := by
  unfold count
  congr 1
  ext c
  simp only [mem_filter]
  exact and_congr_left fun _ ↦ h c (by omega)

lemma cut_agree (σ : Offset k) (h : ∀ c, j ≤ c → (c ∈ free k u x ↔ c ∈ free k u y)) :
    cut k u σ j x ↔ cut k u σ j y := by
  rw [cut,cut,h j le_rfl,count_agree h le_rfl]

lemma ordinal_agree (σ : Offset k) (h : ∀ c, j ≤ c → (c ∈ free k u x ↔ c ∈ free k u y))
    (hi : j-1 ≤ i) : ordinal k u σ i x = ordinal k u σ i y := by
  rw [ordinal,ordinal,count_agree h hi]

lemma I_agree (σ : Offset k) (r : ℕ) (h : influence k u x y < R c) :
    I k u σ r c x = I k u σ r c y := by
  have he : ∀ d, c ≤ d → (d ∈ free k u x ↔ d ∈ free k u y) :=
    fun _ hd ↦ free_above (h.trans_le (R_mono.monotone hd))
  simp only [I,endpoint,cut_agree σ he,ordinal_agree σ he (Nat.sub_le c 1),
    ordinal_agree σ he le_rfl]

lemma protected_free (hj : j ∈ Scales.levels k) (ha : m k ^ 2 ≤ a k u j x)
    (hc : j ≤ c) (ht : c ≤ top k u j x) : c ∉ free k u x :=
  fun h ↦ (mem_filter.mp h).2 ⟨j,hj,ha,by omega,ht⟩

lemma shared_interval (hj : j ∈ Scales.levels k) (hj' : R j ≤ influence k u x y)
    (h : 2 * T k u x y < R j * max (a k u j x) (a k u j y)) :
    ∀ c, j ≤ c → (c ∈ free k u x ↔ c ∈ free k u y) := by
  have he : a k u j x = a k u j y := by
    by_contra hd
    exact h.not_ge (changed_le hj hd)
  rw [← he,max_self] at h
  have hh := (influence_le k u x y).trans_lt h
  have ha : m k ^ 2 ≤ a k u j x := by
    apply le_of_mul_le_mul_left _ (R_pos j)
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_left hj' (sq_nonneg _)).trans_lt hh).le
  rw [← top_radius ha] at hh
  have hb := lt_of_mul_lt_mul_left hh (sq_nonneg _)
  intro c hc
  rcases le_or_gt c (top k u j x) with ht|ht
  · have hy : c ≤ top k u j y := by rwa [top,← index_eq he]
    exact iff_of_false (protected_free hj ha hc ht) (protected_free hj (he ▸ ha) hc hy)
  exact free_above (hb.trans (R_mono ht))

theorem growth_at_disagreement (k : ℕ) (u : ℝ) (σ : Offset k) : DisagreementBound (X := X) k u σ := by
  intro j hj x y hd
  have hn (he : ∀ c, j ≤ c → (c ∈ free k u x ↔ c ∈ free k u y)) : False :=
    hd.elim (fun h ↦ h (cut_agree σ he)) (fun h ↦ h (ordinal_agree σ he (Nat.sub_le j 1)))
  have hb : R j ≤ influence k u x y := le_of_not_gt fun h ↦
    hn fun _ hc ↦ free_above (h.trans_le (R_mono.monotone hc))
  exact ⟨hb,le_of_not_gt fun h ↦ hn (shared_interval hj hb h)⟩

end OnlineMetricMatching.SegmentGuides
