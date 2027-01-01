module

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksCertificate
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max

/-!
# Cost of removed starts

`Certificate.removed_le` charges each removed start to its score, a spending mark,
or one cell of a walk along its final or discarded block.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ} {K : ℝ}
  {x y : Fin n → X} {a R : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
  {B : Fin (D + 1) → Fin n → Finset (Fin n)}

private theorem dyadic (S : Finset (Fin (D + 1))) {u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ l ∈ S, (2 : ℝ) ^ l.val < u) :
    (∑ l ∈ S, (2 : ℝ) ^ l.val) ≤ 2 * u := by
  obtain h | h := S.eq_empty_or_nonempty
  · simp [h, hu]
  let m := S.max' h
  have sub : S.image Fin.val ⊆ range (m.val + 1) := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (S.le_max' l hl)))
  calc
    _ = ∑ i ∈ S.image Fin.val, (2 : ℝ) ^ i :=
      (sum_image (f := fun i ↦ (2 : ℝ) ^ i) Fin.val_injective.injOn).symm
    _ ≤ ∑ i ∈ range (m.val + 1), (2 : ℝ) ^ i :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ by positivity
    _ ≤ _ := by
      have g := geom_sum_mul (2 : ℝ) (m.val + 1)
      rw [pow_succ] at g
      linarith only [g, hs m (S.max'_mem h)]

private theorem bin_close {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : ⌊u / r⌋₊ = ⌊v / r⌋₊) : |u - v| ≤ r := by
  have lo := Nat.floor_le (div_nonneg hu hr.le)
  have hi := Nat.lt_floor_add_one (u / r)
  rw [he] at lo hi
  have lo' := Nat.floor_le (div_nonneg hv hr.le)
  have hi' := Nat.lt_floor_add_one (v / r)
  have hd : |u - v| / r = |u / r - v / r| := by rw [← sub_div, abs_div, abs_of_pos hr]
  rw [← div_le_one hr, hd, abs_le]
  constructor <;> linarith only [lo, hi, lo', hi']

private theorem bin_mass {r d w : ℝ} (hr : 0 < r) (hw : r ≤ w) (hd : 0 ≤ d)
    (S : Finset (Fin n)) (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ w)
    (hm : ∀ A ⊆ S, (∀ i ∈ A, ∀ j ∈ A, |t i - t j| ≤ r) → (∑ i ∈ A, a i) ≤ d * r) :
    (∑ i ∈ S, a i) ≤ 2 * d * w := by
  let f := fun i ↦ ⌊t i / r⌋₊
  let N := ⌊w / r⌋₊ + 1
  have maps : ∀ i ∈ S, f i ∈ range N := fun i hi ↦
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (ht i hi).2 hr.le)))
  rw [← sum_fiberwise_of_maps_to maps a]
  calc
    _ ≤ ∑ _j ∈ range N, d * r := by
      apply sum_le_sum
      intro j _
      apply hm _ (filter_subset _ _)
      intro i hi l hl
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hl, el⟩ := mem_filter.mp hl
      exact bin_close hr (ht i hi).1 (ht l hl).1 (ei.trans el.symm)
    _ = d * ((N : ℝ) * r) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ d * (2 * w) := by
      apply mul_le_mul_of_nonneg_left _ hd
      have hf := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (hr.le.trans hw) hr.le))
      dsimp [N]
      push_cast
      linarith
    _ = _ := by ring

variable (c : Certificate x y a π K D B)

private theorem unspent_level (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    (l : Fin (D + 1)) (S : Finset (Fin n))
    (hs : ∀ i ∈ S, i ∉ c.U ∧ c.l i = l ∧ 0 < a i ∧
      a i < K⁻¹ ^ 10 * 2 ^ l.val ∧ ∀ j, i ∉ B l j) :
    (∑ i ∈ S, a i) ≤ 2 * K⁻¹ ^ 7 * budget x y a π c.U := by
  have kp : 0 < K := by linarith
  have ke : K⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [← sum_fiberwise S c.b a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c.length_sum (by positivity :
    0 ≤ 2 * K⁻¹ ^ 7))
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  let F := S.filter fun i ↦ c.b i = b
  obtain hf | ⟨i, hiF⟩ := F.eq_empty_or_nonempty
  · change (∑ i ∈ F, a i) ≤ _
    rw [hf, sum_empty]
    exact mul_nonneg (by positivity) (c.nonneg b)
  obtain ⟨hi, rfl⟩ := mem_filter.mp hiF
  have cover := c.cover i (hs i hi).1
  rw [(hs i hi).2.1] at cover
  have hw := (mul_le_of_le_one_left (by positivity) ke).trans cover
  apply bin_mass (by positivity) hw (by positivity) _ c.t
  · intro j hj
    obtain ⟨hj, e⟩ := mem_filter.mp hj
    rw [← e]
    exact c.offset j (hs j hj).1
  intro A hA hdiam
  have mem (j) (hj : j ∈ A) := mem_filter.mp (hA hj)
  rw [← mul_assoc, ← pow_add]
  apply le_of_lt
  apply (h.level l).residual
  · intro j hj
    exact ⟨(hs j (mem j hj).1).2.2.1, (hs j (mem j hj).1).2.2.2.1⟩
  · exact fun j hj ↦ (hs j (mem j hj).1).2.2.2.2
  · intro j hj p hp
    exact (c.close j (hs j (mem j hj).1).1 p (hs p (mem p hp).1).1
      ((mem j hj).2.trans (mem p hp).2.symm)).trans (hdiam j hj p hp)

private def allowance (l : Fin (D + 1)) (j : Fin n) : ℝ :=
  if 2 ^ l.val < 4 * c.s j then (2 * K⁻¹ ^ 10) * 2 ^ l.val else 0

private theorem allowance_sum :
    (∑ l, ∑ j, allowance c l j) ≤ 16 * K⁻¹ ^ 10 * ∑ j, c.s j := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  unfold allowance
  rw [← sum_filter, ← mul_sum]
  have h := dyadic (univ.filter fun l : Fin (D + 1) ↦ 2 ^ l.val < 4 * c.s j)
    (mul_nonneg (by norm_num) (c.score_nonneg j)) fun _ hl ↦ (mem_filter.mp hl).2
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * K⁻¹ ^ 10)).trans_eq (by ring)

private theorem small_level (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    (ha : ∀ i, 0 ≤ a i) (l : Fin (D + 1)) (S : Finset (Fin n))
    (hs : ∀ i ∈ S, i ∉ c.U ∧ c.l i = l ∧ K⁻¹ ^ 10 * c.s i < a i) :
    (∑ i ∈ S, a i) ≤ (∑ j, allowance c l j) + 2 * K⁻¹ ^ 7 * budget x y a π c.U := by
  classical
  have info (i) (hi : i ∈ S) :
      0 < a i ∧ a i < K⁻¹ ^ 10 * 2 ^ l.val ∧ ∀ j, i ∈ B l j → 2 ^ l.val < 4 * c.s j := by
    obtain ⟨hu, e, gt⟩ := hs i hi
    have hp := lt_of_le_of_lt (mul_nonneg (by positivity) (c.score_nonneg i)) gt
    subst l
    exact ⟨hp, (c.charge i hu hp).resolve_left gt.not_ge⟩
  let J := univ.filter fun j ↦ 2 ^ l.val < 4 * c.s j
  let spent := fun i ↦ ∃ j, i ∈ B l j
  rw [← sum_filter_add_sum_filter_not S spent]
  apply add_le_add
  · have sub : S.filter spent ⊆ J.biUnion (B l) := by
      intro i hi
      obtain ⟨hi, j, hj⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (info i hi).2.2 j hj⟩, hj⟩
    have dis : (↑J : Set (Fin n)).PairwiseDisjoint (B l) := by
      intro j _ p _ ne
      exact disjoint_left.mpr fun _ hj hp ↦ ne ((h.level l).unique hj hp)
    refine (sum_le_sum_of_subset_of_nonneg sub fun i _ _ ↦ ha i).trans ?_
    unfold allowance
    rw [sum_biUnion dis, ← sum_filter]
    apply sum_le_sum
    intro j _
    obtain e | ⟨i, hi⟩ := (B l j).eq_empty_or_nonempty
    · rw [e, sum_empty]
      positivity
    exact ((h.level l).mass ((h.level l).self hi)).2.le.trans_eq (by ring)
  · apply unspent_level c h hK l
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact ⟨(hs i hi).1, (hs i hi).2.1, (info i hi).1, (info i hi).2.1,
      fun j hj ↦ hn ⟨j, hj⟩⟩

private theorem charges (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ c.Uᶜ, a i) ≤ 17 * K⁻¹ ^ 10 * (∑ i, c.s i) +
      (D + 1 : ℝ) * (2 * K⁻¹ ^ 7 * budget x y a π c.U) := by
  let direct := fun i ↦ a i ≤ K⁻¹ ^ 10 * c.s i
  let S := c.Uᶜ.filter fun i ↦ ¬direct i
  have small : (∑ i ∈ S, a i) ≤
      ∑ l, ((∑ j, allowance c l j) + 2 * K⁻¹ ^ 7 * budget x y a π c.U) := by
    rw [← sum_fiberwise S c.l a]
    apply sum_le_sum
    intro l _
    apply small_level c h hK ha
    intro i hi
    obtain ⟨hi, e⟩ := mem_filter.mp hi
    obtain ⟨hu, hn⟩ := mem_filter.mp hi
    exact ⟨mem_compl.mp hu, e, lt_of_not_ge hn⟩
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at small
  have big : (∑ i ∈ c.Uᶜ.filter direct, a i) ≤ K⁻¹ ^ 10 * ∑ i, c.s i := by
    rw [mul_sum]
    refine (sum_le_sum fun i hi ↦ show a i ≤ K⁻¹ ^ 10 * c.s i from (mem_filter.mp hi).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
      mul_nonneg (by positivity) (c.score_nonneg i)
  rw [← sum_filter_add_sum_filter_not c.Uᶜ direct]
  exact (add_le_add big (small.trans (add_le_add (allowance_sum c) le_rfl))).trans_eq (by ring)

private theorem inv_cube (hK : 3 ≤ K) : K⁻¹ ^ 3 ≤ 1 / 27 := by
  have h := pow_le_pow_left₀ (by norm_num) hK 3
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h)

/-- Including discarded lengths in the budget gives a uniform bound on removed mass. -/
theorem Certificate.removed_le (h : OnlineMarks x a k K D B R)
    (hK : 3 ≤ K) (hD : (D + 2 : ℝ) ≤ 8 * K) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ c.Uᶜ, a i) ≤ 24 * K⁻¹ ^ 6 * budget x y a π c.U := by
  let T := budget x y a π c.U
  have ht : 0 ≤ T := (sum_nonneg fun i _ ↦ c.nonneg i).trans c.length_sum
  have kp : 0 < K := by linarith
  have coeff : 17 * K⁻¹ ^ 10 ≤ K⁻¹ ^ 7 := by
    rw [show 10 = 3 + 7 by decide, pow_add, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [inv_cube hK])
  have h₁ := mul_le_mul coeff c.score_sum (sum_nonneg fun i _ ↦ c.score_nonneg i)
    (by positivity)
  have h₂ : (D + 1 : ℝ) ≤ D + 2 := by linarith
  calc
    _ ≤ K⁻¹ ^ 7 * ((D + 2 : ℝ) * T) + (D + 2 : ℝ) * (2 * K⁻¹ ^ 7 * T) :=
      (charges c h hK ha).trans (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    _ = (D + 2 : ℝ) * (3 * K⁻¹ ^ 7 * T) := by ring
    _ ≤ 8 * K * (3 * K⁻¹ ^ 7 * T) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by
      calc
        _ = 24 * K⁻¹ ^ 6 * T * (K * K⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ kp.ne', mul_one]

/-- Absorption for the comparison budget and the mass assigned on removed rows. -/
theorem Certificate.absorb (h : OnlineMarks x a k K D B R)
    (hK : 3 ≤ K) (hD : (D + 2 : ℝ) ≤ 8 * K) (ha : ∀ i, 0 ≤ a i) :
    budget x y a π c.U ≤ 2 * (∑ i, dist (x i) (y (π i))) ∧
    (∑ i ∈ c.Uᶜ, a i) ≤ K⁻¹ ^ 3 * budget x y a π c.U := by
  have ht := (sum_nonneg fun i _ ↦ c.nonneg i).trans c.length_sum
  have h₁ : 24 * K⁻¹ ^ 6 ≤ K⁻¹ ^ 3 := by
    rw [show 6 = 3 + 3 by decide, pow_add, ← mul_assoc]
    have kp : 0 < K := by linarith
    exact mul_le_of_le_one_left (by positivity) (by linarith only [inv_cube hK])
  have h₂ := (c.removed_le h hK hD ha).trans (mul_le_mul_of_nonneg_right h₁ ht)
  refine ⟨?_, h₂⟩
  have half := h₂.trans (mul_le_mul_of_nonneg_right (inv_cube hK) ht)
  unfold budget at half ht ⊢
  linarith

end OnlineMetricMatching.PathAllocation.OfflineMarks
