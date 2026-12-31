module

public import OnlineMetricMatching.Prices.CheapestCompletion
public import OnlineMetricMatching.Prices.WeightedDerivatives
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differentiating a minimum matching price

A selected sum touches the minimum from above. At any point of differentiability
their derivatives agree, even if the selected minimizer is not unique. This identifies the
slope used in the crossing estimate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function Filter
open Set (Icc uIcc uIcc_of_le)
open scoped Classical NNReal

/-- A feasible node completion problem. -/
structure Task (S : Type) where
  pool : Finset S
  forced : Finset S
  size : ℕ
  inside : forced ⊆ pool
  lower : forced.card ≤ size
  upper : size ≤ pool.card

namespace Task
variable {S : Type} [Fintype S] (T : Task S)

def chosen (p : S → ℝ) : Finset S := (exists_fill T.inside T.lower T.upper p).choose

theorem fill (p : S → ℝ) : Fill T.pool T.forced T.size p (T.chosen p) :=
  (exists_fill T.inside T.lower T.upper p).choose_spec

def total (p : S → ℝ) := ∑ s ∈ T.chosen p, p s

def extra (p : S → ℝ) := T.total p - ∑ s ∈ T.forced, p s

theorem minimal (p q : S → ℝ) : T.total p ≤ ∑ s ∈ T.chosen q, p s :=
  (Prod.Lex.toLex_le_toLex'.mp ((T.fill p).best _ (T.fill q).forced
    (T.fill q).inside (T.fill q).size)).1

theorem total_diff (p q : S → ℝ) {r : ℝ} (h : ∀ i, p i - q i ≤ r) :
    T.total p - T.total q ≤ T.size * r := by
  apply (sub_le_sub_right (T.minimal p q) (T.total q)).trans
  unfold total
  rw [← sum_sub_distrib]
  exact (sum_le_sum fun i _ ↦ h i).trans_eq (by simp [(T.fill q).size])

variable {p : ℝ → S → ℝ} {K : ℝ≥0}

theorem total_lipschitz (hl : ∀ i, LipschitzWith K (fun z ↦ p z i)) :
    LipschitzWith (T.size * K) (fun z ↦ T.total (p z)) := by
  have ht (x y : ℝ) : T.total (p x) - T.total (p y) ≤
      (T.size * K : ℝ≥0) * dist x y := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
    exact T.total_diff _ _ fun i ↦ (le_abs_self _).trans
      (by simpa only [Real.dist_eq] using (hl i).dist_le_mul x y)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨ht x y, by rw [dist_comm]; exact ht y x⟩

theorem touch {z : ℝ} {d : S → ℝ} (hp : ∀ i, HasDerivAt (fun u ↦ p u i) (d i) z)
    (ht : DifferentiableAt ℝ (fun u ↦ T.total (p u)) z) :
    HasDerivAt (fun u ↦ T.total (p u)) (∑ i ∈ T.chosen (p z), d i) z := by
  let g := fun u ↦ ∑ i ∈ T.chosen (p z), p u i
  have hg : HasDerivAt g (∑ i ∈ T.chosen (p z), d i) z :=
    HasDerivAt.fun_sum (A := fun i u ↦ p u i) (fun i _ ↦ hp i)
  have hm : IsLocalMin (fun u ↦ g u - T.total (p u)) z := by
    filter_upwards with u
    change T.total (p z) - T.total (p z) ≤ _
    rw [sub_self]
    exact sub_nonneg.mpr (T.minimal _ _)
  have he := (hg.sub ht.hasDerivAt).deriv
  rw [show deriv (g - fun u ↦ T.total (p u)) z = 0 from hm.deriv_eq_zero] at he
  exact ht.hasDerivAt.congr_deriv (sub_eq_zero.mp he.symm).symm

end Task

/-- An increase of the child union while the parent is still growing. -/
structure Arrival (S : Type) extends Task S where
  s : S
  mem : s ∈ pool
  fresh : s ∉ forced
  room : size < pool.card

namespace Arrival
variable {S : Type} [Fintype S] (a : Arrival S)

def after : Task S where
  pool := a.pool
  forced := insert a.s a.forced
  size := a.size + 1
  inside := insert_subset a.mem a.inside
  lower := (card_insert_le _ _).trans (Nat.succ_le_succ a.lower)
  upper := a.room

theorem added (p : S → ℝ) : ∃ i ∈ a.pool, i ∉ a.chosen p ∧
    a.after.chosen p = insert i (a.chosen p) :=
  (a.fill p).gain (a.after.fill p) (subset_insert _ _) (card_insert_le _ _)

/-- Copy propagated to the parent. -/
def out (p : S → ℝ) := (a.added p).choose

theorem out_spec (p : S → ℝ) :
    a.out p ∈ a.pool ∧ a.out p ∉ a.chosen p ∧
      a.after.chosen p = insert (a.out p) (a.chosen p) := (a.added p).choose_spec

/-- Increment of the completion price. -/
def inc (p : S → ℝ) := a.after.total p - a.total p - p a.s

theorem inc_eq (p : S → ℝ) : a.inc p = p (a.out p) - p a.s := by
  rw [inc, Task.total, (a.out_spec p).2.2, sum_insert (a.out_spec p).2.1, Task.total]
  ring

theorem inc_nonneg (p : S → ℝ) : 0 ≤ a.inc p := by
  have ht := a.after.fill p
  rw [(a.out_spec p).2.2] at ht
  rw [inc_eq]
  exact sub_nonneg.mpr ((a.fill p).replacement a.fresh (a.out_spec p).2.1 ht).1

theorem extra_diff (p : S → ℝ) : a.after.extra p - a.extra p = a.inc p := by
  unfold Task.extra inc
  rw [show a.after.forced = insert a.s a.forced from rfl, sum_insert a.fresh]
  ring

variable {p : ℝ → S → ℝ} {d : S → ℝ} {K : ℝ≥0}

theorem continuous_inc (hl : ∀ i, LipschitzWith K (fun z ↦ p z i)) :
    AbsolutelyContinuousOnInterval (fun z ↦ a.inc (p z)) 0 1 :=
  (((a.after.total_lipschitz hl).lipschitzOnWith.absolutelyContinuousOnInterval).sub
    ((a.toTask.total_lipschitz hl).lipschitzOnWith.absolutelyContinuousOnInterval)).sub
    ((hl a.s).lipschitzOnWith.absolutelyContinuousOnInterval)

/-- Partial derivative along one coin line. -/
theorem slope (hl : ∀ i, LipschitzWith K (fun z ↦ p z i))
    (hd : ∀ z i, HasDerivAt (fun u ↦ p u i) (d i) z) :
    ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 →
      deriv (fun u ↦ a.inc (p u)) z = d (a.out (p z)) - d a.s := by
  have h (T : Task S) : AbsolutelyContinuousOnInterval (fun z ↦ T.total (p z)) 0 1 :=
    (T.total_lipschitz hl).lipschitzOnWith.absolutelyContinuousOnInterval
  filter_upwards [(h a.after).ae_differentiableAt, (h a.toTask).ae_differentiableAt]
    with z h₁ h₂ hz
  have hm : z ∈ uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
  have ht := (((a.after.touch (hd z) (h₁ hm)).sub
    (a.toTask.touch (hd z) (h₂ hm))).sub (hd z a.s)).deriv
  rw [(a.out_spec (p z)).2.2, sum_insert (a.out_spec _).2.1, add_sub_cancel_right] at ht
  exact ht

end Arrival
end OnlineMetricMatching.Tree
