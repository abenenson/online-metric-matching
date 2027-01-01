module

public import OnlineMetricMatching.PathAllocation.Hierarchy.RawBallRank
public import Mathlib.Algebra.BigOperators.Fin

/-! A finite product law for independent scales. Integer distances allow the radius
to be sampled by its integer part, with no change in the partition law. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace OnlineMetricMatching.PathAllocation

abbrev Draw (X : Type) (i : ℕ) := Fin (4 ^ (i-1)) × Equiv.Perm X
abbrev Tape (X : Type) (N : ℕ) := (i : Fin N) → Draw X i.val

/-- One ideal run pairs the ensemble index with the hierarchy draws. -/
abbrev FiniteCoins.Input (X : Type) (k N : ℕ) := Fin (k^32) × Tape X N

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

private theorem product_mean {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a, b) :=
  expect_product univ univ f

/-- Swap the draw at one scale with a fresh draw. -/
theorem tape_factor (i : Fin N) (f : Draw X i.val → ℝ) (g : Tape X N → ℝ)
    (hg : ∀ ω ω', (∀ j, i < j → ω j = ω' j) → g ω = g ω') :
    (𝔼 ω, f (ω i) * g ω) = (𝔼 d, f d) * 𝔼 ω, g ω := by
  let e : Equiv.Perm (Draw X i.val × Tape X N) :=
    { toFun := fun p => (p.2 i, Function.update p.2 i p.1)
      invFun := fun p => (p.2 i, Function.update p.2 i p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have h := Fintype.expect_equiv e (fun p => f (p.2 i) * g p.2)
    (fun p => f p.1 * g p.2) (by
      intro p
      exact congrArg (f (p.2 i) * ·) (hg _ _ fun j hj =>
        (Function.update_of_ne (ne_of_gt hj) p.1 p.2).symm))
  rw [product_mean, product_mean (B := Tape X N) (A := Draw X i.val)] at h
  dsimp only at h
  rw [expect_const univ_nonempty] at h
  simp_rw [← mul_expect, ← expect_mul] at h
  exact h

theorem tape_marginal (i : Fin N) (f : Draw X i.val → ℝ) :
    (𝔼 ω : Tape X N, f (ω i)) = 𝔼 d, f d := by
  simpa using tape_factor i f (fun _ => 1) (by intros; rfl)

/-- Cancellation of overlapping windows in the discrete radius average. -/
private theorem shifted_sum (f : ℕ → ℝ) (a b : ℕ) (l h : ℝ)
    (lo : ∀ j < b, l ≤ f j) (hi : ∀ j < b, f (a+j) ≤ h) :
    ∑ j ∈ range a, (f (b+j) - f j) ≤ (b : ℝ) * (h-l) := by
  have he := congrArg (fun n => ∑ j ∈ range n, f j) (Nat.add_comm a b)
  simp only [sum_range_add] at he
  have hl := sum_le_sum (s := range b) fun j hj => lo j (mem_range.mp hj)
  have hh := sum_le_sum (s := range b) fun j hj => hi j (mem_range.mp hj)
  rw [sum_const, card_range, nsmul_eq_mul] at hl hh
  rw [sum_sub_distrib, mul_sub]
  linarith

namespace SiteMetric

variable (D : SiteMetric X)

def radius {i : ℕ} (d : Draw X i) : ℕ :=
  if i = 0 then 0 else 4 ^ (i-1) + d.1.val

def raw (ω : Tape X N) (i : Fin N) := D.center (radius (ω i)) (ω i).2

/-- Independence against every statistic determined by strictly coarser draws. -/
theorem raw_independent (i : Fin N) (f : (X → X) → ℝ) (g : Tape X N → ℝ)
    (hg : ∀ ω ω', (∀ j, i < j → ω j = ω' j) → g ω = g ω') :
    (𝔼 ω, f (D.raw ω i) * g ω) = (𝔼 ω : Tape X N, f (D.raw ω i)) * 𝔼 ω, g ω := by
  let F (d : Draw X i.val) := f (D.center (radius d) d.2)
  exact (tape_factor i F g hg).trans (congrArg (· * 𝔼 ω, g ω) (tape_marginal i F).symm)

def popLog (x : X) (s : ℕ) : ℝ := Real.log (D.ball x s).card

omit [DecidableEq X] in
theorem popLog_mono (x : X) : Monotone (D.popLog x) := by
  intro a b hab
  apply Real.log_le_log
  · exact_mod_cast card_pos.mpr (D.ball_nonempty x a)
  · exact_mod_cast card_le_card (show D.ball x a ⊆ D.ball x b from
      fun _ h => D.mem_ball.mpr ((D.mem_ball.mp h).trans hab))

omit [DecidableEq X] in
theorem popLog_nonneg (x : X) (s : ℕ) : 0 ≤ D.popLog x s :=
  Real.log_nonneg (by exact_mod_cast (card_pos.mpr (D.ball_nonempty x s)))

omit [DecidableEq X] in
private theorem radius_sum (x : X) (a s : ℕ) (hs : 2*s ≤ a) :
    ∑ j : Fin a, (D.popLog x (a+j.val+s) - D.popLog x (a+j.val-s)) ≤
      2 * (s : ℝ) * (D.popLog x (a*4) - D.popLog x (a*4/8)) := by
  let f := fun j => D.popLog x (a-s+j)
  have h := shifted_sum f a (2*s) (D.popLog x (a*4/8)) (D.popLog x (a*4))
    (fun j _ => D.popLog_mono x (by omega)) (fun j hj => D.popLog_mono x (by omega))
  push_cast at h
  rw [Fin.sum_univ_eq_sum_range (fun j => D.popLog x (a+j+s) - D.popLog x (a+j-s))]
  refine le_trans (sum_le_sum fun j _ => le_of_eq ?_) h
  unfold f
  rw [show a+j+s = a-s+(2*s+j) by omega, show a+j-s = a-s+j by omega]

/-- Single-scale bound, multiplied through by the length of the edge. -/
theorem raw_ball_bound (x : X) (s : ℕ) (i : Fin N) (hs : 8*s ≤ 4^i.val) :
    (4 : ℝ)^i.val * (𝔼 ω : Tape X N, Real.log (countCells (D.ball x s) (D.raw ω i))) ≤
      8 * s * (D.popLog x (4^i.val) - D.popLog x (4^i.val/8)) := by
  let F (d : Draw X i.val) := Real.log (countCells (D.ball x s) (D.center (radius d) d.2))
  change (4 : ℝ)^i.val * (𝔼 ω : Tape X N, F (ω i)) ≤ _
  rw [tape_marginal, product_mean]
  by_cases hz : i.val = 0
  · rw [hz, pow_zero] at hs
    have hzero : s = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero, zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply expect_le univ_nonempty
    intro j _
    unfold F radius
    simp only [hz, ↓reduceIte]
    simpa [hzero] using D.expected_log_count x (s := 0) (u := 0) le_rfl
  let a := 4^(i.val-1)
  have ha : 4^i.val = a*4 := by
    unfold a
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [ha] at hs
  have hr : (4 : ℝ)^i.val = (a : ℝ)*4 := by exact_mod_cast ha
  rw [ha, hr]
  have pa : 0 < (a : ℝ) := by unfold a; positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    (expect_le_expect (g := fun j : Fin a =>
      D.popLog x (a+j.val+s) - D.popLog x (a+j.val-s)) (fun j _ => by
        unfold F radius
        simp only [hz, ↓reduceIte]
        exact D.expected_log_count x (u := a+j.val) (by omega))) (by positivity))
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    show (a : ℝ)*4 = 4*a by ring, mul_assoc, mul_div_cancel₀ _ pa.ne']
  linarith [D.radius_sum x a s (by omega)]

end SiteMetric
end OnlineMetricMatching.PathAllocation
