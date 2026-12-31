module

public import OnlineMetricMatching.GrowthAndCuts.DyadicClasses
public import OnlineMetricMatching.SplitCompetition.ColorCoins

/-!
# Packing and coloring within each group

The small balls at nearby separated centers are disjoint. The growth class
controls their size relative to the union, giving a palette bound independent
of the number of other groups or levels.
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

open Scales (log2_pos)

variable {h : ℕ} {w : ℝ} {g : Key}

def Separated (h : ℕ) (S : Finset X) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R h / 8 ≤ dist x y

omit [Fintype X] in
lemma spaced_net (h : ℕ) (U : Finset X) :
    ∃ S ⊆ U, Separated h S ∧ ∀ x ∈ U, near x S (R h / 8) := by
  let P := U.powerset.filter (Separated h)
  have hp : P.Nonempty := ⟨∅, by simp [P, Separated]⟩
  obtain ⟨S, hs, hm⟩ := exists_max_image P card hp
  obtain ⟨hu, hd⟩ := mem_filter.mp hs
  rw [mem_powerset] at hu
  refine ⟨S, hu, hd, ?_⟩
  intro x hx
  by_contra hn
  unfold near at hn
  push Not at hn
  have hx' : x ∉ S := fun h' ↦ (hn x h').not_ge (by rw [dist_self]; have := R_pos h; positivity)
  have hi : insert x S ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hu), ?_⟩
    intro u hu' v hv hne
    rcases mem_insert.mp hu' with rfl | hu'
    · exact (hn v ((mem_insert.mp hv).resolve_left (Ne.symm hne))).le
    rcases mem_insert.mp hv with rfl | hv
    · rw [dist_comm]; exact (hn u ((mem_insert.mp hu').resolve_left hne)).le
    exact hd u hu' v hv hne
  have := hm _ hi
  rw [card_insert_of_notMem hx'] at this
  omega

lemma nearby_card (hk : Space k X) {S : Finset X} (hs : S ⊆ sites k w σ h g) (hd : Separated h S)
    (x : X) (hx : ∀ u ∈ S, dist x u ≤ 16 * R h) :
    (S.card : ℝ) ≤ exp (2 * (2:ℝ)^g.1) := by
  by_cases hn : S.Nonempty
  · let B (u : X) := ball ((h : ℤ) - 6) u
    let V := S.biUnion B
    have h₁ : (2:ℝ) ^ ((h : ℤ) - 6) = 2 ^ h / 64 := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      norm_num
    have h₂ : (2:ℝ) ^ ((h : ℤ) + 6) = 2 ^ h * 64 := by
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      norm_num
    have hp : (0:ℝ) < 2 ^ h := by positivity
    have hsmall {u v : X} (hv : v ∈ B u) : dist u v ≤ 2 ^ h / 64 :=
      ((mem_filter.mp hv).2).trans h₁.le
    have hpair : (S : Set X).PairwiseDisjoint B := by
      intro u hu v hv hne
      apply disjoint_left.mpr
      intro y hy hy'
      have hu' := hd u hu v hv hne
      unfold R at hu'
      linarith [dist_triangle_right u v y, hsmall hy, hsmall hy']
    have hsum : ∑ u ∈ S, ((B u).card : ℝ) = V.card := by
      unfold V
      rw [card_biUnion hpair, Nat.cast_sum]
    have hv : 0 < (V.card : ℝ) := by
      obtain ⟨u, hu⟩ := hn
      have hm : B u ⊆ V := fun y hy ↦ mem_biUnion.mpr ⟨u, hu, hy⟩
      exact lt_of_lt_of_le (by linarith [Scales.ball_one ((h : ℤ) - 6) u] : 0 < ((B u).card : ℝ))
        (by exact_mod_cast card_le_card hm)
    have hu (u : X) (hu : u ∈ S) : (V.card : ℝ) ≤ exp (2 * (2:ℝ)^g.1) * (B u).card := by
      have hsub : V ⊆ ball ((h : ℤ) + 6) u := by
        intro y hy
        obtain ⟨v, hv', hy'⟩ := mem_biUnion.mp hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [h₂]
        have ha := hx u hu
        have hb := hx v hv'
        unfold R at ha hb
        linarith [dist_triangle_left u v x, dist_triangle u v y, hsmall hy']
      apply le_trans (by exact_mod_cast card_le_card hsub :
        (V.card : ℝ) ≤ (ball ((h : ℤ) + 6) u).card)
      have he : index k w h u = g.1 := congrArg Prod.fst (mem_filter.mp (hs hu)).2
      have hg := a_lower hk w h u
      unfold a G M at hg
      rw [he] at hg
      push_cast at hg
      have hlo := Scales.ball_one ((h : ℤ) - 6) u
      have hhi := Scales.ball_one ((h : ℤ) + 6) u
      unfold B
      rw [← log_le_log_iff (by linarith) (by positivity),
        log_mul (by positivity) (by positivity), log_exp]
      have hl := bits_upper (show 1 ≤ (ball ((h:ℤ)-6) u).card by exact_mod_cast hlo)
      have hu' := (lt_div_iff₀ log2_pos).mp (sub_lt_iff_lt_add.mpr hl)
      have hh := log_le_bits (ball ((h:ℤ)+6) u).card
      have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [mul_le_mul_of_nonneg_right hg log2_pos.le,
        mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 2 * (2:ℝ)^g.1 by positivity),log2_pos]
    have htot := sum_le_sum hu
    rw [sum_const, nsmul_eq_mul, ← mul_sum, hsum] at htot
    exact le_of_mul_le_mul_right htot hv
  simp [not_nonempty_iff_eq_empty.mp hn, (exp_pos _).le]

lemma color_net (hk : Space k X) {S : Finset X} (hs : S ⊆ sites k w σ h g) (hd : Separated h S) :
    ∃ c : X → ℕ, (∀ x ∈ S, c x < 1 + ⌈exp (2 * (2:ℝ)^g.1)⌉₊) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ≤ 16 * R h → c x ≠ c y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert x S hx ih =>
    have hsub := subset_insert x S
    have hs' := hsub.trans hs
    have hd' : Separated h S := fun u hu v hv ↦ hd u (hsub hu) v (hsub hv)
    obtain ⟨c, hc, hc'⟩ := ih hs' hd'
    let W := S.filter fun y ↦ dist x y ≤ 16 * R h
    have hW : W ⊆ S := filter_subset _ _
    have hw := nearby_card hk (hW.trans hs')
      (fun u hu v hv ↦ hd' u (hW hu) v (hW hv)) x (fun _ hy ↦ (mem_filter.mp hy).2)
    have hw' : W.card ≤ ⌈exp (2 * (2:ℝ)^g.1)⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil _)
    have hcard : (W.image c).card < (range (1 + ⌈exp (2 * (2:ℝ)^g.1)⌉₊)).card := by
      rw [card_range]
      exact card_image_le.trans_lt (by omega)
    obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
    let d (y : X) := if y = x then i else c y
    have he (y : X) (hy : y ∈ S) : d y = c y :=
      ite_eq_right (by rintro rfl; contradiction)
    have hf (y : X) (hy : y ∈ S) (hu : dist x y ≤ 16 * R h) : d x ≠ d y := by
      rw [he y hy, show d x = i by simp [d]]
      exact fun hh ↦ hn (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hu⟩, hh.symm⟩)
    refine ⟨d, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · simpa [d] using mem_range.mp hi
      rw [he y hy]
      exact hc y hy
    intro u hu v hv hne hdist
    rcases mem_insert.mp hu with rfl | hu
    · exact hf v ((mem_insert.mp hv).resolve_left (Ne.symm hne)) hdist
    rcases mem_insert.mp hv with rfl | hv
    · exact (hf u ((mem_insert.mp hu).resolve_left hne) (by rwa [dist_comm])).symm
    rw [he u hu, he v hv]
    exact hc' u hu v hv hne hdist

private lemma palette (g : Key) :
    log (↑(1 + ⌈exp (2 * (2:ℝ)^g.1)⌉₊ : ℕ) : ℝ) ≤ 4 * (2:ℝ)^g.1 := by
  let v := (2:ℝ)^g.1
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hp : 1 ≤ exp (2*v) := one_le_exp (by linarith)
  have ht := Nat.ceil_lt_add_one (exp_pos (2*v)).le
  push_cast
  apply (log_le_iff_le_exp (by positivity)).mpr
  change 1 + (⌈exp (2*v)⌉₊ : ℝ) ≤ exp (4*v)
  rw [show 4*v = 2*v + 2*v by ring,exp_add]
  have hs : 3 ≤ exp (2*v) := by linarith [add_one_le_exp (2*v)]
  linarith [mul_le_mul_of_nonneg_right hs (exp_pos (2*v)).le]

theorem nets_exist (hk : Space k X) (u : ℝ) (σ : Offset k) :
    ∃ N : Nets X, Valid k u σ N := by
  have aux (j : ℕ) (g : Key) : ∃ S : Finset X, S ⊆ sites k u σ j g ∧ Separated j S ∧
      ∀ x ∈ sites k u σ j g, near x S (R j / 8) := by
    exact spaced_net j (sites k u σ j g : Finset X)
  choose S hs hd hc using aux
  choose f hf ht using fun j g ↦ color_net hk (hs j g) (hd j g)
  exact ⟨fun j g ↦ ⟨S j g, f j g, 1 + ⌈exp (2 * (2:ℝ)^g.1)⌉₊⟩,
    fun j _ ↦ hs j,fun j _ ↦ hc j,fun j _ ↦ hd j,fun j _ ↦ hf j,
    fun _ _ g ↦ ⟨Nat.le_add_right _ _,palette g⟩,fun j _ ↦ ht j⟩

end OnlineMetricMatching.SegmentGuides
