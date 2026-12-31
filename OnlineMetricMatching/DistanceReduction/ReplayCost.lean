module

public import OnlineMetricMatching.DistanceReduction.DyadicPhases

/-!
# Expected cost across phases

The potential includes the negative of the current simulation cost. This cancels
replayed work at entry and charges each finished simulation twice. The aspect reduction sums
these charges over dyadic budgets.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset

namespace Lottery
variable {α : Type} (p : Lottery α)

theorem mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : p.mean f ≤ p.mean g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _) (p.nonneg i)

theorem add (f g : α → ℝ) :
    p.mean (fun i ↦ f i + g i) = p.mean f + p.mean g := by
  simp [mean, mul_add, sum_add_distrib]

theorem mul (c : ℝ) (f : α → ℝ) :
    p.mean (fun i ↦ c * f i) = c * p.mean f := by
  simp [mean, mul_sum, mul_left_comm c]

theorem const (c : ℝ) : p.mean (fun _ ↦ c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

end Lottery

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X} {C : ℝ}

/-- Prefix cost guarantee for a lottery of replays, including all work since time zero. -/
def ReplayBound (p : Lottery (Replay v)) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    p.mean (fun r ↦ cost v x (r.play x h)) ≤ 2 * C * budget (opt v x)

variable [DecidableEq S] (p : Lottery (Replay v)) (hc : 0 ≤ C) (hp : ReplayBound p C)
include hc hp

theorem mean_balance {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) :
    p.mean (fun r ↦ r.balance x h) ≤ 4 * C * budget (opt v x) := by
  induction x using Fin.consInduction with
  | elim0 =>
    have he : (fun r : Replay v ↦ r.balance Fin.elim0 h) = fun _ ↦ (0 : ℝ) := by
      funext r
      simp [Replay.balance, Replay.live, potential, cost]
    rw [he, p.const]
    exact mul_nonneg (by positivity) ((opt_nonneg h).trans (le_budget _))
  | cons y x ih =>
    have hs := Nat.le_of_succ_le h
    apply (p.mono fun r ↦ r.balance_step x y h).trans
    rw [p.add]
    specialize ih hs
    by_cases he : budget (opt v x) = budget (opt v (push y x))
    · simp only [ite_eq_left he, p.const, add_zero]
      rw [← he]
      exact ih
    · simp only [ite_eq_right he, p.mul]
      have ht := budget_step (opt_nonneg hs) (opt_mono x y h) he
      linarith [hp x hs, mul_le_mul_of_nonneg_left ht hc]

/-- Uniform bounded-budget simulations imply an all-scale competitive rule. -/
theorem phase_reduction : Competitive v (p.map Replay.rule) (12 * C) := by
  intro n x h
  change p.mean (fun r ↦ cost v x (r.rule.run x h)) ≤ _
  have ho := opt_nonneg (v := v) (x := x) h
  have hb : budget (opt v x) ≤ 2 * opt v x := by
    rcases ho.eq_or_lt with he|he
    · simp [← he, budget]
    · exact (budget_lt he).le
  calc
    _ ≤ p.mean (fun r ↦ r.balance x h + cost v x (r.play x h)) := by
      apply p.mono
      intro r
      rw [Replay.balance, sub_add_cancel]
      exact le_add_of_nonneg_right (potential_nonneg _ _ _)
    _ ≤ _ := by
      rw [p.add]
      linarith [mean_balance p hc hp x h, hp x h, mul_le_mul_of_nonneg_left hb hc]

end OnlineMetricMatching
