module

public import OnlineMetricMatching.BelowCut.PathWeight

/-!
# One injection for each node

A node has one segment number. Use that guide's injection on the entire
original sequence to estimate its child excesses. Changing the reference
between nodes requires no compatibility between their occupied sets.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [Fintype X]

variable (H : Tree.Hierarchy X) (R : ℕ → X → ℕ)

def index (l : ℕ) (v : Finset X) := if h : v.Nonempty then R l h.choose else 0

def fee (l : ℕ) (x : X) := 2 ^ l * H.weight l (H.cell (l+1) x)

lemma fee_nn (l : ℕ) (x : X) : 0 ≤ fee H l x :=
  mul_nonneg (by positivity) (weight_nonneg ..)

def error (t : ℕ → X) (v : X) (l : ℕ) :=
  fee H l v * ind (H.cell l v ≠ H.cell l (t (R l v)))

theorem reference_bound {b : ℕ} [Fintype S] (s : S → X) (v : Fin b → X)
    (a : ℕ → Fin b → S) (hi : ∀ r, Injective (a r))
    (hr : ∀ l ≤ H.J, ∀ x y, H.cell (l+1) x = H.cell (l+1) y → R l x = R l y) :
    H.bill s v (H.J + 1) univ ≤
      ∑ i, ∑ l ∈ range (H.J+1), error H R (fun r ↦ s (a r i)) (v i) l := by
  unfold error
  rw [H.bill_levels, sum_comm (s := univ)]
  apply sum_le_sum
  intro l hl
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  let T := fun w : Finset X ↦ a (index R l w)
  calc
    _ ≤ ∑ w ∈ H.below (l+1) univ, ∑ i, if v i ∈ w then
        fee H l (v i) * ind (H.cell l (v i) ≠ H.cell l (s (T w i))) else 0 := by
      apply sum_le_sum
      intro w hw
      obtain ⟨y, _, rfl⟩ := mem_image.mp hw
      have hn : H.Node (l+1) (H.cell (l+1) y) := ⟨y,rfl⟩
      apply le_trans (mul_le_mul_of_nonneg_left
        (H.excess_le s v hl' hn (hi (index R l (H.cell (l+1) y)))) (fee_nn H l y))
      unfold fee
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      split
      · rename_i hy
        rw [H.same _ _ _ hy]
        simp [Tree.Hierarchy.cut,ind,T]
      · simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold Tree.Hierarchy.below
      rw [sum_eq_single_of_mem _ (mem_image_of_mem (H.cell (l+1)) (mem_univ (v i))),
        ite_eq_left (H.mem ..)]
      · have h : (H.cell (l+1) (v i)).Nonempty := ⟨_,H.mem ..⟩
        unfold T index
        rw [dite_eq_left h,hr l hl' _ _ (H.same _ _ _ h.choose_spec)]
      · intro w hw hn
        obtain ⟨y, _, hy⟩ := mem_image.mp hw
        exact ite_eq_right fun h ↦ hn (H.cell_eq ⟨y, hy⟩ h).symm

end OnlineMetricMatching.SegmentGuides.Online
