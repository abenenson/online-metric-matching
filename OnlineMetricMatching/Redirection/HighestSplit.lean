module

public import OnlineMetricMatching.Redirection.OriginalPath

/-!
# Redirection at the highest eligible split

Above the move, retain the charges on the original path. On the destination
segment the reference is exactly the new request. All splits below its stop,
even across several later segments, are paid for by the path bound below a cut.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

def total (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (t : ℕ → X) (x : X) :=
  ∑ r ∈ guides k, toll k u σ N z r x (t r)

lemma below_sum (hk : Space k X) (g : Geometry k u σ N z) (hy : present k u σ r y) :
    ∑ l ∈ range (D k u σ r y), fee (tree g) l y ≤ pathLoss k * Z k u σ r y := by
  by_cases hd : 0 < D k u σ r y
  · rw [Z,ite_eq_left hd]
    exact tree_path hk g (lower_cut hy hd)
  simp [Z,Nat.eq_zero_of_not_pos hd]

lemma selected (hk : Space k X) (g : Geometry k u σ N z) (t : ℕ → X) (x : X) :
    let v := move k u σ N z t x
    dist x v ≤ 8 * total k u σ N z t x ∧
    (∑ l ∈ levels k, error (tree g) (ordinal k u σ) t v l) ≤
      (∑ l ∈ levels k, original g t x l) + pathLoss k * total k u σ N z t x := by
  have hp := path_nn k
  have ht : 0 ≤ total k u σ N z t x := sum_nonneg fun i _ ↦ (parts g i x (t i)).1
  let S := (levels k).filter (eligible k u σ N z t x)
  by_cases hs : S.Nonempty
  · let j := S.max' hs
    let r := ordinal k u σ j x
    have hf : first k u σ N z j x (t r) := (mem_filter.mp (S.max'_mem hs)).2
    have hL := Nat.le_of_lt_succ (mem_range.mp hf.1)
    have hx : j ∈ segment k u σ r x := segment_mem.mpr ⟨hL,rfl⟩
    have hy : j ∈ segment k u σ r (t r) :=
      segment_mem.mpr ⟨hL,(ordinal_eq hf.2.1).symm⟩
    have hb : toll k u σ N z r x (t r) ≤ total k u σ N z t x :=
      single_le_sum (fun i _ ↦ (parts g i x (t i)).1) (ordinal_mem σ u j x)
    have hv : move k u σ N z t x = t r := dite_eq_left hs
    obtain ⟨hc,hz⟩ := move_bounds g hx hf
    dsimp only
    rw [hv]
    refine ⟨hc.trans (mul_le_mul_of_nonneg_left hb (by norm_num)),?_⟩
    let d := D k u σ r (t r)
    have hd : d ≤ j := D_le hy
    have hd' : range d ⊆ levels k := range_mono (hd.trans (Nat.le_succ_of_le hL))
    apply le_trans _ (add_le_add le_rfl ((below_sum hk g ⟨_,hy⟩).trans
      (mul_le_mul_of_nonneg_left (hz.trans hb) hp)))
    have heq : ∑ l ∈ range d, fee (tree g) l (t r) =
        ∑ l ∈ levels k, if l < d then fee (tree g) l (t r) else 0 := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter,mem_range]
      exact ⟨fun h ↦ ⟨hd' (mem_range.mpr h),h⟩,And.right⟩
    rw [heq,← sum_add_distrib]
    refine sum_le_sum fun l hl' ↦ ?_
    by_cases hl : j < l
    · apply le_add_of_le_of_nonneg (unchanged g t hl'
        (same_lower (mem_range.mp hl').le hl ((first_iff g).mp hf).2.1) ?_) ?_
      · intro i hi h
        exact (hl.trans_le hi).not_ge (S.le_max' _ (mem_filter.mpr ⟨h.1,h⟩))
      split <;> [exact fee_nn ..; exact le_rfl]
    apply le_add_of_nonneg_of_le (original_nn g t)
    by_cases h : l < d
    · rw [ite_eq_left h,error,ind]
      split <;> simp [fee_nn]
    have ho : ordinal k u σ l (t r) = r :=
      (segment_mem.mp (segment_interval ⟨_,hy⟩ (not_lt.mp h) ((not_lt.mp hl).trans (le_U hy)))).2
    simp [error,ho,ind,h]
  have hv : move k u σ N z t x = x := dite_eq_right hs
  dsimp only
  rw [hv,dist_self]
  refine ⟨by positivity,le_add_of_le_of_nonneg (sum_le_sum fun l hl' ↦ ?_) (mul_nonneg hp ht)⟩
  exact unchanged g t hl' rfl fun j _ h ↦ hs ⟨j,mem_filter.mpr ⟨h.1,h⟩⟩

end OnlineMetricMatching.SegmentGuides.Online
