module

public import OnlineMetricMatching.PathAllocation.Hierarchy.HierarchyGeometry
public import Mathlib.Data.Fintype.BigOperators

/-! Weighted ball estimates. The population windows telescope with a two-level
shift. Each raw name contributes only at its own level and finer levels. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace OnlineMetricMatching.PathAllocation

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- Sum over any subset of levels whose lengths are bounded by R. -/
theorem length_sum_le (S : Finset (Fin N)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ S, (4 : ℝ)^i.val ≤ R) :
    ∑ i ∈ S, (4 : ℝ)^i.val ≤ 4/3 * R := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; positivity
  let j := S.max' hs
  have hsub : S.image Fin.val ⊆ range (j.val+1) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (show i ≤ j from le_max' _ _ hi))
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun n => (4 : ℝ)^n) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image (fun _ _ _ _ he => Fin.ext he)] at hsum
  exact hsum.trans ((geometric_length _).trans (mul_le_mul_of_nonneg_left
    (h j (S.max'_mem hs)) (by norm_num)))

/-- Indicator of a split plus the logarithmic number of names. -/
def loss (n : ℕ) : ℝ := (if 1 < n then 1 else 0) + Real.log n

theorem loss_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ loss n := by
  unfold loss
  exact add_nonneg (by split <;> norm_num) (Real.log_nonneg (by exact_mod_cast hn))

theorem loss_le {n : ℕ} (hn : 0 < n) : loss n ≤ 3 * Real.log n := by
  unfold loss
  split
  · rename_i h
    have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from h)
    have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith [Real.log_le_log (by norm_num) h₂]
  · linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

namespace SiteMetric

variable (D : SiteMetric X) {k : ℕ}

omit [DecidableEq X] in
theorem popLog_le (hk : Fintype.card X ≤ k) (x : X) (s : ℕ) :
    D.popLog x s ≤ Real.log k :=
  Real.log_le_log (by exact_mod_cast card_pos.mpr (D.ball_nonempty x s))
    (by exact_mod_cast (card_le_univ _).trans hk)

omit [DecidableEq X] in
/-- A site occurs in at most two population windows, counted logarithmically. -/
theorem growth_sum (hk : Fintype.card X ≤ k) (x : X) (n : ℕ) :
    ∑ i : Fin n, (D.popLog x (4^i.val) - D.popLog x (4^i.val/8)) ≤ 2 * Real.log k := by
  let f := fun i : ℕ => D.popLog x (4^i/8)
  let g := fun i => f (i+1) + f i
  rw [Fin.sum_univ_eq_sum_range (fun i => D.popLog x (4^i) - D.popLog x (4^i/8))]
  calc
    _ ≤ ∑ i ∈ range n, (g (i+1) - g i) := by
      apply sum_le_sum
      intro i _
      have h : D.popLog x (4^i) ≤ f (i+1+1) := by
        apply D.popLog_mono
        rw [pow_succ, pow_succ]
        omega
      unfold g
      change _ - f i ≤ _
      linarith
    _ ≤ _ := by
      rw [sum_range_sub]
      unfold g f
      linarith [D.popLog_le hk x (4^(n+1)/8), D.popLog_le hk x (4^n/8),
        D.popLog_nonneg x (4^(0+1)/8), D.popLog_nonneg x (4^0/8)]

omit [DecidableEq X] in
theorem count_log_le {Y : Type} [DecidableEq Y] (hk : Fintype.card X ≤ k)
    (x : X) (s : ℕ) (f : X → Y) :
    Real.log (countCells (D.ball x s) f) ≤ Real.log k :=
  Real.log_le_log (by exact_mod_cast D.count_pos x s f)
    (by exact_mod_cast (card_image_le.trans (card_le_univ (D.ball x s))).trans hk)

/-- The fine scales contribute at most a geometric tail. All coarser scales
together cost at most twice the single-window coefficient. -/
theorem weighted_raw_ball (hk : Fintype.card X ≤ k) (x : X) (s n : ℕ) :
    (𝔼 ω : Tape X n, ∑ i, (4 : ℝ)^i.val *
      Real.log (countCells (D.ball x s) (D.raw ω i))) ≤ 80/3 * s * Real.log k := by
  let G := fun i : Fin n => D.popLog x (4^i.val) - D.popLog x (4^i.val/8)
  have hl : 0 ≤ Real.log k := (D.popLog_nonneg x s).trans (D.popLog_le hk x s)
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ i : Fin n, (8 * (s : ℝ) * G i +
        (if 4^i.val < 8*s then (4 : ℝ)^i.val else 0) * Real.log k) := by
      apply sum_le_sum
      intro i _
      rw [← mul_expect]
      by_cases hi : 4^i.val < 8*s
      · rw [ite_eq_left hi]
        have hg : 0 ≤ G i := sub_nonneg.mpr (D.popLog_mono x (Nat.div_le_self _ _))
        exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
          (expect_le univ_nonempty fun ω _ => D.count_log_le hk x s (D.raw ω i)) (by positivity))
      · rw [ite_eq_right hi, zero_mul, add_zero]
        exact D.raw_ball_bound x s i (le_of_not_gt hi)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_filter]
      have h := length_sum_le (univ.filter fun i : Fin n => 4^i.val < 8*s)
        (R := 8*s) (by positivity) (by
          intro i hi
          exact_mod_cast le_of_lt (mem_filter.mp hi).2)
      have hg : ∑ i, G i ≤ 2 * Real.log k := D.growth_sum hk x n
      linarith [mul_le_mul_of_nonneg_right h hl,
        mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 8*s by positivity)]

/-- Restrict each coordinate of a name to values attained on the ball. -/
theorem refined_count_le (ω : Tape X N) (i : Fin N) (x : X) (s : ℕ) :
    countCells (D.ball x s) (D.refined ω i) ≤
      ∏ j, if i ≤ j then countCells (D.ball x s) (D.raw ω j) else 1 := by
  let A := D.ball x s
  let P (j : Fin N) := if i ≤ j then A.image (D.raw ω j) else {x}
  let pad (v : Fin N → X) := fun j => v (max i j)
  have h : A.image (D.refined ω i) ⊆ (Fintype.piFinset P).image pad := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨fun j => if i ≤ j then D.raw ω j y else x, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      unfold P
      split
      · exact mem_image_of_mem _ hy
      · exact mem_singleton_self _
    · funext j
      simp [pad, refined]
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [Fintype.card_piFinset]
  apply le_of_eq
  apply prod_congr rfl
  intro j _
  unfold P
  split <;> simp [countCells, A]

theorem refined_log_le (ω : Tape X N) (i : Fin N) (x : X) (s : ℕ) :
    Real.log (countCells (D.ball x s) (D.refined ω i)) ≤
      ∑ j, if i ≤ j then Real.log (countCells (D.ball x s) (D.raw ω j)) else 0 := by
  have h := D.refined_count_le ω i x s
  have hp (j : Fin N) : 0 < (if i ≤ j then countCells (D.ball x s) (D.raw ω j) else 1) := by
    split
    · exact D.count_pos _ _ _
    · decide
  refine (Real.log_le_log (by exact_mod_cast D.count_pos x s (D.refined ω i))
    (Nat.cast_le (α := ℝ) |>.mpr h)).trans_eq ?_
  rw [Nat.cast_prod, Real.log_prod (fun j _ => by exact_mod_cast (hp j).ne')]
  apply sum_congr rfl
  intro j _
  split <;> simp only [Nat.cast_one, Real.log_one]

/-- Exchanging the sums charges each raw logarithm to a geometric series of edges. -/
theorem refinement_cost (ω : Tape X N) (x : X) (s : ℕ) :
    ∑ i, (4 : ℝ)^i.val * Real.log (countCells (D.ball x s) (D.refined ω i)) ≤
      4/3 * ∑ i, (4 : ℝ)^i.val * Real.log (countCells (D.ball x s) (D.raw ω i)) := by
  let f (j : Fin N) := Real.log (countCells (D.ball x s) (D.raw ω j))
  calc
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, (if i ≤ j then (4 : ℝ)^i.val else 0) * f j := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (D.refined_log_le ω i x s) (by positivity :
        0 ≤ (4 : ℝ)^i.val)).trans_eq ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      split <;> simp [f]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro j _
      rw [← sum_mul, ← sum_filter, ← mul_assoc]
      have hf : 0 ≤ f j := Real.log_nonneg (by exact_mod_cast D.count_pos x s (D.raw ω j))
      apply mul_le_mul_of_nonneg_right _ hf
      apply length_sum_le _ (by positivity)
      intro i hi
      exact pow_le_pow_right₀ (by norm_num) (show i.val ≤ j.val from (mem_filter.mp hi).2)

/-- The weighted refined ball bound (B), uniform in the number of levels. -/
theorem weighted_refined_ball (hk : Fintype.card X ≤ k) (x : X) (s n : ℕ) :
    (𝔼 ω : Tape X n, ∑ i, (4 : ℝ)^i.val *
      loss (countCells (D.ball x s) (D.refined ω i))) ≤
      320/3 * (10 + Real.log k) * s := by
  calc
    _ ≤ 𝔼 ω : Tape X n, 4 * ∑ i, (4 : ℝ)^i.val *
        Real.log (countCells (D.ball x s) (D.raw ω i)) := by
      apply expect_le_expect
      intro ω _
      refine le_trans (b := 3 * ∑ i, (4 : ℝ)^i.val *
          Real.log (countCells (D.ball x s) (D.refined ω i))) ?_ ?_
      · rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_left_comm (3 : ℝ)]
        exact mul_le_mul_of_nonneg_left (loss_le (D.count_pos x s _)) (by positivity)
      · linarith [D.refinement_cost ω x s]
    _ ≤ _ := by
      rw [← mul_expect]
      linarith [D.weighted_raw_ball hk x s n, Nat.cast_nonneg (α := ℝ) s]

/-- A raw statistic at a finer level factors against any function of a coarser
refinement, in particular against a ball split at that level. -/
theorem raw_refined_independent {i j : Fin N} (hij : i < j) (f : (X → X) → ℝ)
    (g : (X → Fin N → X) → ℝ) :
    (𝔼 ω : Tape X N, f (D.raw ω i) * g (D.refined ω j)) =
      (𝔼 ω : Tape X N, f (D.raw ω i)) * 𝔼 ω : Tape X N, g (D.refined ω j) := by
  apply D.raw_independent
  intro ω ω' h
  apply congrArg g
  funext y l
  unfold refined raw
  rw [h _ (lt_of_lt_of_le hij (le_max_left j l))]

def splitIndicator (ω : Tape X N) (i : Fin N) (x : X) (s : ℕ) : ℝ :=
  if 1 < countCells (D.ball x s) (D.refined ω i) then 1 else 0

theorem split_probability (hk : Fintype.card X ≤ k) (x : X) (s : ℕ) (i : Fin N) :
    (𝔼 ω : Tape X N, D.splitIndicator ω i x s) ≤
      min 1 (320/3 * (10 + Real.log k) * s / 4^i.val) := by
  apply le_min
  · apply expect_le univ_nonempty
    intro ω _
    unfold splitIndicator
    split <;> norm_num
  rw [le_div_iff₀ (by positivity), mul_comm, mul_expect]
  refine le_trans (expect_le_expect ?_) (D.weighted_refined_ball hk x s N)
  intro ω _
  refine le_trans ?_ (single_le_sum (f := fun j => (4 : ℝ)^j.val *
      loss (countCells (D.ball x s) (D.refined ω j)))
    (fun j _ => mul_nonneg (by positivity) (loss_nonneg (D.count_pos x s _))) (mem_univ i))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_right (Real.log_nonneg (by
    exact_mod_cast D.count_pos x s (D.refined ω i)))

theorem raw_split_factor {i j : Fin N} (hij : i < j) (x : X) (s t : ℕ) :
    (𝔼 ω : Tape X N, Real.log (countCells (D.ball x s) (D.raw ω i)) *
      D.splitIndicator ω j x t) =
    (𝔼 ω : Tape X N, Real.log (countCells (D.ball x s) (D.raw ω i))) *
      𝔼 ω : Tape X N, D.splitIndicator ω j x t :=
  D.raw_refined_independent hij (fun f => Real.log (countCells (D.ball x s) f))
    (fun g => if 1 < countCells (D.ball x t) g then 1 else 0)

omit [DecidableEq X] in
theorem mem_ball_floor {s : ℝ} (hs : 0 ≤ s) (x y : X) :
    y ∈ D.ball x ⌊s⌋₊ ↔ (D.dist x y : ℝ) ≤ s :=
  D.mem_ball.trans (Nat.le_floor_iff hs)

theorem weighted_refined_ball_real (hk : Fintype.card X ≤ k) (x : X) {s : ℝ}
    (hs : 0 ≤ s) (n : ℕ) :
    (𝔼 ω : Tape X n, ∑ i, (4 : ℝ)^i.val *
      loss (countCells (D.ball x ⌊s⌋₊) (D.refined ω i))) ≤
      320/3 * (10 + Real.log k) * s := by
  have hl := (D.popLog_nonneg x 0).trans (D.popLog_le hk x 0)
  exact (D.weighted_refined_ball hk x ⌊s⌋₊ n).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hs) (by positivity))

/-- A separated pair witnesses a split of the closed ball through its second endpoint. -/
theorem expected_tree_distance (hk : Fintype.card X ≤ k) (x y : X) (n : ℕ) :
    (𝔼 ω : Tape X n, D.treeDist ω x y) ≤ 640/3 * (10 + Real.log k) * D.dist x y := by
  let A := D.ball x (D.dist x y)
  calc
    _ ≤ 𝔼 ω : Tape X n, 2 * ∑ i, (4 : ℝ)^i.val * loss (countCells A (D.refined ω i)) := by
      apply expect_le_expect
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i _
      have hp : 0 < countCells A (D.refined ω i) := D.count_pos _ _ _
      unfold edgeCost
      split
      · exact mul_nonneg (by positivity) (loss_nonneg hp)
      · rename_i h
        have hx : x ∈ A := D.mem_ball.mpr (by simp [D.refl])
        have hy : y ∈ A := D.mem_ball.mpr le_rfl
        have hs : 1 < countCells A (D.refined ω i) := one_lt_card.mpr
          ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h⟩
        apply le_mul_of_one_le_right (by positivity)
        rw [loss, ite_eq_left hs]
        exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hp))
    _ ≤ _ := by
      rw [← mul_expect]
      unfold A
      linarith [D.weighted_refined_ball hk x (D.dist x y) n]

end SiteMetric
end OnlineMetricMatching.PathAllocation
