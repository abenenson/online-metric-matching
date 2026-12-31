module

public import OnlineMetricMatching.RunningTime.TreeCommands.History

/-!
# Physical slots of the component policy

The cache takes (k+1)^29 tape entries. Every natural array needed for
tree service fits one slot of (k+1)^40 addresses, including the entire
occupied matrix. The slot bases are below the common polynomial cap.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

open Scales (L)
open OnlineMetricMatching.RunningTime.Layout (stride)
open Doubling (slot)
variable {k i j : ℕ}

lemma square_le (hk : 1 ≤ k) : stride k * stride k ≤ (k+1)^40 := by
  have hp : 1 ≤ stride k := by unfold stride; omega
  have h := Layout.space_needed hk
  calc
    _ = stride k ^ 2 := (sq _).symm
    _ ≤ stride k ^ 3 := Nat.pow_le_pow_right hp (by decide)
    _ ≤ (k+1)^29 := by omega
    _ ≤ (k+1)^40 := Nat.pow_le_pow_right (by omega) (by decide)

lemma stride_le (hk : 1 ≤ k) : stride k ≤ (k+1)^40 := by
  have h : 1 ≤ stride k := by unfold stride; omega
  exact (Nat.le_mul_of_pos_left _ h).trans (square_le hk)

lemma slot_ceiling (hk : 1 ≤ k) : slot k 29 40 296 ≤ (k+1)^50 := by
  have hl : (k+1)^29 ≤ (k+1)^40 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 2^10 ≤ (k+1)^10 := Nat.pow_le_pow_left (by omega) _
  have hb := Nat.mul_le_mul_left ((k+1)^40) hp
  have hn : 1 ≤ (k+1)^40 := Nat.one_le_pow _ _ (by omega)
  rw [show 50 = 40+10 by decide,pow_add,slot]
  apply le_trans _ hb
  norm_num
  omega

lemma slot_bound (hk : 1 ≤ k) (hi : i ≤ 296) :
    256 ≤ slot k 29 40 i ∧ slot k 29 40 i ≤ (k+1)^50 := by
  have h := slot_ceiling hk
  have := Nat.mul_le_mul_right ((k+1)^40) hi
  unfold slot at *
  omega

lemma slot_gap (hk : 1 ≤ k) (h : i < j) :
    slot k 29 40 i + stride k * stride k ≤ slot k 29 40 j := by
  have he := Nat.mul_le_mul_right ((k+1)^40) h
  rw [Nat.succ_mul] at he
  have := square_le hk
  unfold slot
  omega

lemma slot_step (hk : 1 ≤ k) (h : i < j) :
    slot k 29 40 i + stride k ≤ slot k 29 40 j := by
  have he := Nat.mul_le_mul_right ((k+1)^40) h
  rw [Nat.succ_mul] at he
  have := stride_le hk
  unfold slot
  omega

lemma base_cap (hk : 1 ≤ k) : treeBase k ≤ (k+1)^50 := by
  have := Layout.space_needed hk
  have h := slot_ceiling hk
  unfold slot at h
  unfold treeBase
  omega

lemma stride_cap (hk : 1 ≤ k) : stride k ≤ (k+1)^50 :=
  (stride_le hk).trans (Nat.pow_le_pow_right (by omega) (by decide))

/-- Equalities for the registers whose contents describe physical addresses. -/
structure Pointers (k : ℕ) (s : State) : Prop where
  requests : s.nat 85 = slot k 29 40 85
  answers : s.nat 88 = slot k 29 40 88
  advice : s.nat 21 = slot k 29 40 (96+21)
  winners : s.nat 24 = slot k 29 40 (96+24)
  ordinals : s.nat 27 = slot k 29 40 (96+163)
  ranks : s.nat 28 = slot k 29 40 (96+160)
  occupied : s.nat 200 = slot k 29 40 (96+200)
  tape : s.nat 25 = treeBase k
  width : s.nat 26 = stride k

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} {D : Data X S b T}
  {s t : State}

/-- Only the answer vector is changed below the policy scratch area. -/
lemma Preserves.policyFrame (f : Preserves D n s t) (hn : s.nat 82 = n)
    (hs : s.nat 31 = slot k 29 40 96) (ho : s.nat 200 = slot k 29 40 (96+200)) :
    Doubling.PolicyFrame s t := by
  have le : s.nat 31 ≤ s.nat 200 := by rw [hs,ho,slot,slot]; omega
  refine ⟨?_,?_,f.draws,f.remaining⟩
  · intro i h₁ h₂ h₃ h₄ h₅
    exact f.nat i (by unfold safe; omega) (by omega) (by omega) (.inl (by omega))
  intro i _ h _
  exact f.real i (by omega) (by omega)

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
