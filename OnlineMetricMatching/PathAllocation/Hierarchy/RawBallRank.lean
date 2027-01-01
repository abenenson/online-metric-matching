module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Uniform first centers and the candidate count of a single closed ball. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace OnlineMetricMatching.PathAllocation

structure SiteMetric (X : Type) where
  dist : X → X → ℕ
  refl : ∀ x, dist x x = 0
  sep : ∀ x y, dist x y = 0 → x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

variable {X Y : Type} [Fintype X]

def countCells [DecidableEq Y] (A : Finset X) (f : X → Y) := (A.image f).card

namespace SiteMetric
variable (D : SiteMetric X)

def ball (x : X) (s : ℕ) := univ.filter fun y => D.dist x y ≤ s

@[simp] theorem mem_ball {x y : X} {s : ℕ} : y ∈ D.ball x s ↔ D.dist x y ≤ s := by
  simp [ball]

theorem ball_nonempty (x : X) (s : ℕ) : (D.ball x s).Nonempty :=
  ⟨x, D.mem_ball.mpr (by simp [D.refl])⟩

theorem count_pos [DecidableEq Y] (x : X) (s : ℕ) (f : X → Y) :
    0 < countCells (D.ball x s) f :=
  card_pos.mpr ((D.ball_nonempty x s).image f)

def rank (π : Equiv.Perm X) (x : X) := Fintype.equivFin X (π x)

def first (π : Equiv.Perm X) (A : Finset X) (h : A.Nonempty) : X :=
  (A.exists_min_image (rank π) h).choose

theorem first_spec (π : Equiv.Perm X) (A : Finset X) (h : A.Nonempty) :
    first π A h ∈ A ∧ ∀ y ∈ A, rank π (first π A h) ≤ rank π y :=
  (A.exists_min_image (rank π) h).choose_spec

theorem first_eq (π : Equiv.Perm X) (A : Finset X) (h : A.Nonempty)
    {x : X} (hx : x ∈ A) (hm : ∀ y ∈ A, rank π x ≤ rank π y) : first π A h = x :=
  π.injective ((Fintype.equivFin X).injective
    (le_antisymm ((first_spec π A h).2 x hx) (hm _ (first_spec π A h).1)))

/-- Relabeling the permutation interchanges the probabilities of any two minima. -/
theorem first_uniform [DecidableEq X] (A : Finset X) (h : A.Nonempty) (x : X) (hx : x ∈ A) :
    (𝔼 π : Equiv.Perm X, if first π A h = x then (1 : ℝ) else 0) = 1 / A.card := by
  have same (y : X) (hy : y ∈ A) :
      (𝔼 π : Equiv.Perm X, if first π A h = x then (1 : ℝ) else 0) =
      (𝔼 π : Equiv.Perm X, if first π A h = y then (1 : ℝ) else 0) := by
    let τ := Equiv.swap x y
    have ht (z : X) (hz : z ∈ A) : τ z ∈ A := by
      by_cases hzx : z = x
      · simpa [τ, hzx] using hy
      by_cases hzy : z = y
      · simpa [τ, hzy] using hx
      rwa [show τ z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
    let e : Equiv.Perm (Equiv.Perm X) :=
      ⟨fun π => τ.trans π, fun π => τ.trans π,
        fun π => by ext; simp [τ], fun π => by ext; simp [τ]⟩
    apply Fintype.expect_equiv e
    intro π
    have he : first (e π) A h = τ (first π A h) := by
      apply first_eq _ _ _ (ht _ (first_spec π A h).1)
      intro z hz
      simpa [rank, e, τ] using (first_spec π A h).2 _ (ht z hz)
    simp only [he, show τ (first π A h) = y ↔ first π A h = x by
      rw [← Equiv.eq_symm_apply]; simp [τ]]
  apply (eq_div_iff (by exact_mod_cast (card_pos.mpr h).ne' : (A.card : ℝ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ y ∈ A, 𝔼 π : Equiv.Perm X, if first π A h = y then (1 : ℝ) else 0 :=
      sum_congr rfl same
    _ = 1 := by
      rw [← expect_sum_comm]
      simp [fun π => (first_spec π A h).1]

def center (u : ℕ) (π : Equiv.Perm X) (x : X) :=
  first π (D.ball x u) (D.ball_nonempty x u)

theorem center_mem (u : ℕ) (π : Equiv.Perm X) (x : X) : D.dist x (D.center u π x) ≤ u :=
  D.mem_ball.mp (first_spec π _ (D.ball_nonempty x u)).1

variable [DecidableEq X]

/-- Count possible winners by adjoining one outer site at a time to the inner ball. -/
theorem expected_count (x : X) {s u : ℕ} (hs : s ≤ u) :
    (𝔼 π : Equiv.Perm X, (countCells (D.ball x s) (D.center u π) : ℝ)) ≤
      ((D.ball x (u+s)).card : ℝ) / (D.ball x (u-s)).card := by
  let A := D.ball x (u-s)
  let B := D.ball x (u+s)
  let f (π : Equiv.Perm X) (z : X) : ℝ :=
    if first π (insert z A) (insert_nonempty z A) = z then 1 else 0
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (D.ball_nonempty x (u-s))
  calc
    _ ≤ 𝔼 π : Equiv.Perm X, ∑ z ∈ B, f π z := by
      apply expect_le_expect
      intro π _
      let C := (D.ball x s).image (D.center u π)
      have sub : C ⊆ B := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact D.mem_ball.mpr ((D.triangle _ y _).trans
          ((Nat.add_le_add (D.mem_ball.mp hy) (D.center_mem u π y)).trans_eq (Nat.add_comm _ _)))
      change (C.card : ℝ) ≤ _
      calc
        _ = ∑ z ∈ C, f π z := by
          have hw (z : X) (hz : z ∈ C) : f π z = 1 := by
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
            unfold f
            apply ite_eq_left
            apply first_eq _ _ _ (mem_insert_self _ _)
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact le_rfl
            apply (first_spec π _ (D.ball_nonempty y u)).2
            apply D.mem_ball.mpr
            have hxy := D.mem_ball.mp hy
            have hxw := D.mem_ball.mp hw
            have h := D.triangle y x w
            rw [D.symm y x] at h
            omega
          rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun z _ _ => by unfold f; split <;> norm_num
    _ ≤ ∑ _z ∈ B, 1 / (A.card : ℝ) := by
      rw [expect_sum_comm]
      apply sum_le_sum
      intro z _
      unfold f
      rw [first_uniform _ _ _ (mem_insert_self _ _)]
      exact one_div_le_one_div_of_le ha (by exact_mod_cast card_le_card (subset_insert z A))
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem expected_log_count (x : X) {s u : ℕ} (hs : s ≤ u) :
    (𝔼 π : Equiv.Perm X, Real.log (countCells (D.ball x s) (D.center u π))) ≤
      Real.log (D.ball x (u+s)).card - Real.log (D.ball x (u-s)).card := by
  let t := ((D.ball x (u+s)).card : ℝ) / (D.ball x (u-s)).card
  have hp (n : ℕ) : 0 < ((D.ball x n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (D.ball_nonempty x n)
  have ht : 0 < t := div_pos (hp _) (hp _)
  let c (π : Equiv.Perm X) : ℝ := countCells (D.ball x s) (D.center u π)
  rw [← Real.log_div (hp _).ne' (hp _).ne']
  calc
    _ ≤ 𝔼 π, (c π / t - 1 + Real.log t) := by
      apply expect_le_expect
      intro π _
      have hc : 0 < c π := by unfold c; exact_mod_cast D.count_pos x s (D.center u π)
      have h := Real.log_le_sub_one_of_pos (div_pos hc ht)
      rw [Real.log_div hc.ne' ht.ne'] at h
      exact sub_le_iff_le_add.mp h
    _ ≤ Real.log t := by
      rw [expect_add_distrib, expect_sub_distrib, ← expect_div, expect_const univ_nonempty,
        expect_const univ_nonempty]
      exact add_le_of_nonpos_left (sub_nonpos.mpr ((div_le_one ht).mpr (D.expected_count x hs)))

end SiteMetric
end OnlineMetricMatching.PathAllocation
