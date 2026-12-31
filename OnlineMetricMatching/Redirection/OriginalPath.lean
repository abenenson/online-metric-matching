module

public import OnlineMetricMatching.Redirection.StopPayment

/-!
# Errors above the chosen split

Until the move the child does not change. Any reference outside that child
separated above its own segment, since otherwise it would have forced an
eligible move. Sum those errors on the original path up to the upper cut.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable (g : Geometry k u σ N z)

def above (x y : X) (r l : ℕ) : ℝ :=
  if l ∈ segment k u σ r x ∧ separatedAbove k u σ N z (U k u σ r x + 1) x y
    then fee (tree g) l x else 0

lemma above_nn : 0 ≤ above g x y r l := by
  unfold above
  split <;> [exact fee_nn ..; exact le_rfl]

lemma above_sum (hk : Space k X) (x y : X) (r : ℕ) :
    ∑ l ∈ levels k, above g x y r l ≤ pathLoss k * toll k u σ N z r x y := by
  have hp := path_nn k
  have ht := (parts g r x y).1
  by_cases he : present k u σ r x ∧ separatedAbove k u σ N z (U k u σ r x + 1) x y
  · have hu : U k u σ r x < L k := by
      obtain ⟨j,hj,hl,_⟩ := he.2
      exact hl.trans (Nat.le_of_lt_succ (mem_range.mp hj))
    apply le_trans _ (mul_le_mul_of_nonneg_left (parts g r x y).2.2.1 hp)
    rw [upper,ite_eq_left ⟨he.1,hu⟩,ind,ite_eq_left he.2,mul_one]
    apply le_trans _ (tree_path hk g (upper_cut he.1 hu))
    rw [show (∑ l ∈ levels k, above g x y r l) =
        ∑ l ∈ range (U k u σ r x+1), above g x y r l by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ hu.le))
      exact fun l _ hl ↦ ite_eq_right fun hh ↦ hl (mem_range.mpr (Nat.lt_succ_of_le (le_U hh.1)))]
    refine sum_le_sum fun l _ ↦ ?_
    unfold above
    split <;> [exact le_rfl; exact fee_nn ..]
  rw [sum_eq_zero]
  · positivity
  exact fun i _ ↦ ite_eq_right fun hh ↦ he ⟨⟨i,hh.1⟩,hh.2⟩

def original (t : ℕ → X) (x : X) (l : ℕ) := ∑ r ∈ guides k, above g x (t r) r l

lemma original_nn (t : ℕ → X) : 0 ≤ original g t x l := sum_nonneg fun _ _ ↦ above_nn _

lemma unchanged (t : ℕ → X) (hl : l ∈ levels k)
    (hy : (tree g).cell l x = (tree g).cell l y)
    (hn : ∀ j ≥ l, ¬ eligible k u σ N z t x j) :
    error (tree g) (ordinal k u σ) t y l ≤ original g t x l := by
  have hL := Nat.le_of_lt_succ (mem_range.mp hl)
  have ht := same_lower (H := tree g) (show l+1 ≤ (tree g).J+1 by exact Nat.succ_le_succ hL)
    (Nat.le_succ _) hy
  have ho := ordinal_eq ((together_iff g).mpr ht)
  rw [error,← hy,← ho,fee,← ht,← fee]
  let a := ordinal k u σ l x
  by_cases he : (tree g).cell l x = (tree g).cell l (t a)
  · rw [ind,ite_eq_right (not_not.mpr he),mul_zero]
    exact original_nn ..
  rw [ind,ite_eq_left he,mul_one,original]
  have hr : l ∈ segment k u σ a x := segment_mem.mpr ⟨hL,rfl⟩
  obtain ⟨j,hj,hlj,hf⟩ := (separated_iff g hL).mpr he
  have hu : U k u σ a x < j := by
    by_contra! hu
    have ht := (segment_mem.mp (segment_interval ⟨_,hr⟩ ((D_le hr).trans hlj) hu)).2
    apply hn j hlj
    unfold eligible
    rw [ht]
    exact hf
  apply le_trans _ (single_le_sum (fun _ _ ↦ above_nn _) (ordinal_mem σ u l x))
  rw [above,ite_eq_left ⟨hr,j,hj,hu,hf⟩]

end OnlineMetricMatching.SegmentGuides.Online
