module

public import OnlineMetricMatching.PathAllocation.Hierarchy.Hierarchy
public import OnlineMetricMatching.PathAllocation.Coverage.OfferBudget
public import Mathlib.Algebra.Order.Floor.Semifield

/-! The sampled partitions as a budget tape. Raw and refined names use the same
alphabet. Repeating a raw name in every coordinate does not change its count. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleTree
open Finset
open scoped Classical BigOperators
open OfferBudget (level level_pos dyad dyad_pos below)

variable {X : Type} [Fintype X] [DecidableEq X] {N n : ℕ} (D : SiteMetric X)

def K (k : ℕ) : ℝ := 10 + bits k

def L (k : ℕ) : ℕ := 1 + ⌈Real.log (K k) / Real.log 2⌉₊

def depth (k : ℕ) : ℕ := ⌈3 * Real.log (K k) / Real.log 4⌉₊

def top (k : ℕ) := Nat.clog 2 (16*k^12)

def exponents (k : ℕ) := range (top k + 1)

def budgetTape (N : ℕ) :
    OfferBudget.Tape X (Tape X N) (Fin N → X) (Fin N → X) N where
  raw ω i x _ := D.raw ω i x
  refined := D.refined

theorem stop (k : ℕ) (i : Fin (topLevel k + 1)) (hi : i.val + 1 < topLevel k + 1) :
    level i < 2*(k : ℝ)^2 := by
  have h : i.val < Nat.clog 4 (2*k^2) := Nat.lt_of_succ_lt_succ hi
  unfold level
  exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp h

variable [MetricSpace X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ))

omit [DecidableEq X] in
include hd in
theorem ball_eq (x : X) {s : ℝ} (hs : 0 ≤ s) : ball x s = D.ball x ⌊s⌋₊ := by
  ext y
  rw [mem_ball, hd, D.mem_ball_floor hs]

omit [DecidableEq X] in
include hd in
theorem pop_ratio (x : X) (i : Fin N) :
    Real.log (pop x (level i) / pop x (level i / 8)) =
      D.popLog x (4^i.val) - D.popLog x (4^i.val/8) := by
  have hp := level_pos i
  have hq : 0 ≤ level i / 8 := by positivity
  rw [Real.log_div (one_pos.trans_le (pop_one x hp.le)).ne'
    (one_pos.trans_le (pop_one x hq)).ne']
  have he : ⌊level i⌋₊ = 4^i.val := by
    rw [show level i = ((4^i.val : ℕ) : ℝ) by simp [level], Nat.floor_natCast]
  unfold pop
  rw [ball_eq D hd x hp.le, ball_eq D hd x hq, Nat.floor_div_ofNat, he]
  rfl

omit [Fintype X] [MetricSpace X] in
private theorem name_decision (N : ℕ) :
    (fun a b : Fin N → X => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin N → X)) :=
  Subsingleton.elim _ _

include hd in
theorem raw_count (ω : Tape X N) (x : X) (i : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    count ((budgetTape D N).raw ω i) x s =
      (countCells (D.ball x ⌊s⌋₊) (D.raw ω i) : ℝ) := by
  let rep (z : X) := fun _ : Fin N => z
  have hinj : Function.Injective rep := fun _ _ h => congrFun h i
  unfold count countCells
  rw [ball_eq D hd x hs, name_decision (X := X) N]
  change (((D.ball x ⌊s⌋₊).image (rep ∘ D.raw ω i)).card : ℝ) = _
  rw [← image_image, card_image_of_injective _ hinj]

include hd in
theorem raw_estimate (x : X) (i : Fin N) {s : ℝ} (hs : 0 < s) (hi : s ≤ level i / 8) :
    (𝔼 ω, OfferBudget.rawLog (budgetTape D N) x i s ω) ≤
      8 * (s / level i) * Real.log (pop x (level i) / pop x (level i / 8)) := by
  have hf := Nat.floor_le hs.le
  have h : 8 * ⌊s⌋₊ ≤ 4^i.val := by
    have h' : 8 * (⌊s⌋₊ : ℝ) ≤ (4:ℝ)^i.val := by unfold level at hi; linarith
    exact_mod_cast h'
  have hm := sub_nonneg.mpr (D.popLog_mono x (Nat.div_le_self (4^i.val) 8))
  simp only [OfferBudget.rawLog, raw_count D hd _ x i hs.le, pop_ratio D hd]
  apply (mul_le_mul_iff_right₀ (level_pos i)).mp
  refine (D.raw_ball_bound x _ i h).trans ?_
  rw [← mul_assoc (level i), mul_left_comm (level i) 8, mul_div_cancel₀ _ (level_pos i).ne']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hm

include hd in
theorem estimates {k : ℕ} (hk : Fintype.card X ≤ k) (x : X) (N : ℕ) :
    OfferBudget.Estimates (budgetTape D N) x (K k) (320/3) where
  refined s hs := by
    have hx : Nonempty X := ⟨x⟩
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (Fintype.card_pos (α := X)).trans_le hk
    have hk'' : 10 + Real.log k ≤ K k := add_le_add_right (log_bits hk') _
    refine le_trans ?_ ((D.weighted_refined_ball_real hk x hs.le N).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk'' (by norm_num)) hs.le))
    apply le_of_eq
    apply expect_congr rfl
    intro ω _
    apply sum_congr rfl
    intro i _
    unfold OfferBudget.splitAt mark count loss countCells
    rw [ball_eq D hd x hs.le, name_decision (X := X) N]
    simp [budgetTape, level]
  raw i _ hs hi := raw_estimate D hd x i hs hi
  independent j i h H _ _ := by
    exact D.raw_refined_independent h
      (fun f => Real.log (count (fun y _ => f y : X → Fin N → X) x (8*H)))
      (fun g => mark (1 < count g x (2*H)))

include hd in
/-- The expectation uses one common set of radius indices for all samples. -/
theorem expected_budget_ceil {k : ℕ} (hk : Fintype.card X ≤ k) (x : X) {a : ℝ} (ha : 0 < a) :
    (𝔼 ω, OfferBudget.F (budgetTape D (topLevel k+1)) x (exponents k)
      (depth k) (K k) a ω) ≤ 160000*(320/3)*K k*(L k : ℝ)^2*a :=
  OfferBudget.expected_budget_ceil (exponents k) ha (by norm_num) hk (stop k)
    rfl rfl rfl (estimates D hd hk x _)

end OnlineMetricMatching.PathAllocation.SampleTree
