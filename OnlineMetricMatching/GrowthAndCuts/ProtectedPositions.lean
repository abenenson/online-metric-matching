module

public import OnlineMetricMatching.GrowthAndCuts.SegmentNumbers

/-!
# Counting protected positions

Every protecting index consumes at least a square of the period in growth.
Covering the protected positions by their intervals then bounds segment
length by counting the remaining free ranks.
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

def protectedSet (k : ℕ) (u : ℝ) (x : X) :=
  (positions k).filter fun c ↦ protects k u c x

lemma index_le (hk : Space k X) (u : ℝ) (i : ℕ) (x : X) :
    index k u i x ≤ q k + 1 := by
  apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
  rw [pow_succ, q_pow]
  exact (a_bound hk u i x).trans (by linarith [(cube k).1])

lemma protected_count (hk : Space k X) (u : ℝ) (x : X) :
    ((protectedSet k u x).card : ℝ) ≤ 70 * m k * (2 * q k + 2) := by
  let S := (levels k).filter fun i ↦ m k ^ 2 ≤ a k u i x
  have hs : (S.card : ℝ) ≤ 70 * m k := by
    apply le_of_mul_le_mul_right _ (pow_pos (m_pos k) 2)
    calc
      _ = ∑ _i ∈ S, m k ^ 2 := by simp
      _ ≤ ∑ i ∈ S, a k u i x := sum_le_sum fun _ hi ↦ (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ levels k, a k u i x := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun i _ _ ↦ (a_pos ..).le
      _ ≤ 70 * K k := a_sum hk u x
      _ ≤ _ := by linarith [(cube k).1]
  let interval (i : ℕ) := Icc (i - q k) (top k u i x)
  have hu : protectedSet k u x ⊆ S.biUnion interval := by
    intro c hc
    obtain ⟨i,hi,hf,hl,ht⟩ := (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hf⟩,
      mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hl,ht⟩⟩
  have hv : ∀ i ∈ S, (interval i).card ≤ 2*q k + 2 := by
    intro i _
    have := index_le hk u i x
    simp only [interval,top,Nat.card_Icc]
    omega
  have h := (card_le_card hu).trans (card_biUnion_le_card_mul _ interval _ hv)
  exact le_trans (by exact_mod_cast h : _ ≤ (S.card : ℝ) * (2*q k + 2))
    (mul_le_mul_of_nonneg_right hs (by positivity))

lemma count_gap (h : ordinal k u σ i x = ordinal k u σ j x) :
    count k u i x < count k u j x + period k := by
  have he := Nat.add_left_cancel h
  have h₁ := Nat.div_add_mod (count k u i x + shift k σ) (period k)
  have h₂ := Nat.div_add_mod (count k u j x + shift k σ) (period k)
  rw [he] at h₁
  have := Nat.mod_lt (count k u i x + shift k σ) (period_pos k)
  omega

lemma segment_span (h : present k u σ r x) :
    U k u σ r x + 1 - D k u σ r x ≤ period k + (protectedSet k u x).card := by
  let lo := D k u σ r x
  let hi := U k u σ r x
  let S (j : ℕ) := (free k u x).filter (j < ·)
  have hl : lo ≤ hi := D_le (U_mem h)
  have hu : hi ≤ L k := (segment_mem.mp (U_mem h)).1
  have ht : Ioc lo hi ⊆ (S lo \ S hi) ∪ protectedSet k u x := by
    intro c hc
    obtain ⟨hd,hj⟩ := mem_Ioc.mp hc
    have hp : c ∈ positions k := mem_Icc.mpr ⟨by omega,hj.trans hu⟩
    by_cases hf : protects k u c x
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hf⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hf⟩,hd⟩,
      fun hm ↦ hj.not_gt (mem_filter.mp hm).2⟩)
  have hs : S hi ⊆ S lo := fun _ hc ↦ mem_filter.mpr
    ⟨(mem_filter.mp hc).1,hl.trans_lt (mem_filter.mp hc).2⟩
  have hb := (card_le_card ht).trans (card_union_le _ _)
  rw [Nat.card_Ioc,card_sdiff_of_subset hs] at hb
  have hg : (S lo).card < (S hi).card + period k :=
    count_gap ((segment_mem.mp (D_mem h)).2.trans (segment_mem.mp (U_mem h)).2.symm)
  change hi + 1 - lo ≤ _
  have := period_pos k
  omega

def lengthLoss (k : ℕ) : ℝ := 1 + 70 * (2 * q k + 2)

lemma segment_length (hk : Space k X) (u : ℝ) (σ : Offset k) (r : ℕ) (x : X) :
    ((segment k u σ r x).card : ℝ) ≤ lengthLoss k * m k := by
  have hm := m_pos k
  by_cases h : present k u σ r x
  · have hs : segment k u σ r x ⊆ Icc (D k u σ r x) (U k u σ r x) :=
      fun _ hj ↦ mem_Icc.mpr ⟨D_le hj,le_U hj⟩
    have hu := card_le_card hs
    rw [Nat.card_Icc] at hu
    have ht : ((segment k u σ r x).card : ℝ) ≤ m k + (protectedSet k u x).card := by
      unfold m
      exact_mod_cast hu.trans (segment_span h)
    unfold lengthLoss
    linarith [protected_count hk u x]
  unfold present at h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  unfold lengthLoss
  positivity

lemma lengthLoss_le (k : ℕ) : lengthLoss k ≤ 600 * (1 + log (K k)) := by
  unfold lengthLoss
  linarith [q_bound k, log_nonneg (show 1 ≤ K k by linarith [K_ge k])]

/-- The finite class range discards no passing power, including at the top level. -/
lemma a_greatest (hk : Space k X) (u : ℝ) (j : ℕ) (x : X) :
    IsGreatest {v : ℝ | ∃ b : ℕ, pass u j b x ∧ v = 2^b} (a k u j x) := by
  refine ⟨⟨_,(mem_filter.mp (index_mem k u j x)).2,rfl⟩,?_⟩
  rintro _ ⟨b,⟨y,hy,hd⟩,rfl⟩
  have ht : (2:ℝ)^b ≤ ((12 + bits k : ℕ) : ℝ) := by
    have hg := G_upper hk 6 j y
    push_cast at hg ⊢
    linarith [(mem_filter.mp hy).2]
  have hb : b ∈ classes k := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    have hh := log_le_log (by positivity) ht
    rw [log_pow] at hh
    have he := le_of_mul_le_mul_right (hh.trans (log_le_bits _)) Scales.log2_pos
    exact_mod_cast he
  have hm : b ∈ passing k u j x := mem_filter.mpr ⟨hb,y,hy,hd⟩
  exact pow_le_pow_right₀ (by norm_num) (le_sup (f := id) hm)

lemma no_cut_zero (k : ℕ) (u : ℝ) (σ : Offset k) (x : X) :
    ¬ cut k u σ 0 x := fun h ↦ Nat.not_succ_le_zero _ (mem_Icc.mp (mem_filter.mp h.1).1).1

/-- The shifted quotient counts precisely the cut positions strictly above the split. -/
lemma ordinal_count (k : ℕ) (u : ℝ) (σ : Offset k) (j : ℕ) (x : X) :
    ordinal k u σ j x = 1 + ((positions k).filter fun c ↦ j < c ∧ cut k u σ c x).card := by
  let C (t : ℕ) := (positions k).filter fun c ↦ t < c ∧ cut k u σ c x
  have top_eq (t : ℕ) (h : L k ≤ t) : ordinal k u σ t x = 1 + (C t).card := by
    have he : C t = ∅ := eq_empty_of_forall_notMem fun _ hm ↦
      (mem_filter.mp hm).2.1.not_ge ((mem_Icc.mp (mem_filter.mp hm).1).2.trans h)
    rw [he,card_empty,ordinal,count_zero h,zero_add,shift,
      Nat.div_eq_of_lt (Nat.mod_lt _ (period_pos k))]
  suffices ∀ n t : ℕ, L k ≤ t+n → ordinal k u σ t x = 1 + (C t).card from
    this (L k) j (by omega)
  intro n
  induction n with
  | zero => exact fun t h ↦ top_eq t h
  | succ n ih =>
    intro t ht
    have hs := ordinal_step (c := t+1) (by omega) u σ x
    rw [Nat.add_sub_cancel,ih (t+1) (by omega)] at hs
    by_cases h : cut k u σ (t+1) x
    · have hp := (mem_filter.mp h.1).1
      have he : C t = insert (t+1) (C (t+1)) := by
        ext c
        by_cases hc : c = t+1
        · simp [C,hc,hp,h]
        simp only [C,mem_filter,mem_insert,hc,false_or,show t < c ↔ t+1 < c by omega]
      rw [he,card_insert_of_notMem (by simp [C])]
      simpa only [ite_eq_left h,add_assoc] using hs
    have he : C t = C (t+1) := by
      ext c
      by_cases hc : c = t+1
      · simp [C,hc,h]
      simp only [C,mem_filter,show t < c ↔ t+1 < c by omega]
    simpa [he,h] using hs

end OnlineMetricMatching.SegmentGuides
