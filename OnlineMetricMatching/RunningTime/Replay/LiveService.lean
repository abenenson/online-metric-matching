module

public import OnlineMetricMatching.RunningTime.Replay.PrefixBudget
public import OnlineMetricMatching.RunningTime.Replay.FreeCopies

/-!
# Live service with doubled prefix budgets

A simulation need only be stable during a phase. Composing the free
copy translation with the live permutation preserves the actual past.
Subtracting the current replay cost in the potential yields the same
expected bound for strict overflow resets as for geometric buckets.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

variable {X S : Type} [Fintype S] [MetricSpace X] {v : S → X} {n : ℕ}

/-- A simulation may restart from time zero at each change of budget. -/
structure Simulation (v : S → X) where
  play : ∀ {n : ℕ}, (Fin n → X) → n ≤ Fintype.card S → Fin n → S
  legal : ∀ {n : ℕ} (x : Fin n → X) h, Injective (play x h)
  stable : ∀ {n : ℕ} (x : Fin n → X) (y : X) h,
    budget v x = budget v (push y x) →
    Fin.tail (play (push y x) h) = play x (Nat.le_of_succ_le h)

namespace Simulation
variable [DecidableEq S] (p : Simulation v)

/-- Reconcile the new replay of the past with the old one. -/
def bridge (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) : Equiv.Perm S :=
  if budget v x = budget v (push y x) then Equiv.refl S
  else translate (Fin.tail (p.play (push y x) h)) (p.play x (Nat.le_of_succ_le h))

theorem bridge_spec (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    let a := Fin.tail (p.play (push y x) h)
    let b := p.play x (Nat.le_of_succ_le h)
    (∀ r, p.bridge x y h (a r) = b r) ∧ potential v a (p.bridge x y h) ≤
      if budget v x = budget v (push y x) then 0 else cost v x a + cost v x b := by
  dsimp only [bridge]
  split
  · rename_i he
    exact ⟨fun r ↦ congrFun (p.stable x y h he) r, by simp [potential]⟩
  · have t := translate_spec v x (Fin.tail (p.play (push y x) h)) (p.play x (Nat.le_of_succ_le h))
      ((p.legal _ h).comp (Fin.succ_injective _)) (p.legal _ _)
    exact ⟨t.1, t.2.2⟩

/-- The live bijection, extended on used labels to remember the actual decisions. -/
def live : {n : ℕ} → (Fin n → X) → n ≤ Fintype.card S → Equiv.Perm S
  | 0, _, _ => Equiv.refl S
  | _ + 1, x, h => (p.bridge (Fin.tail x) (x 0) h).trans
      (live (Fin.tail x) (Nat.le_of_succ_le h))

theorem live_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.live (push y x) h =
      (p.bridge x y h).trans (p.live x (Nat.le_of_succ_le h)) := by
  rw [live]
  simp [push]

/-- The implemented rule. -/
def rule : Rule X S where
  run x h := p.live x h ∘ p.play x h
  legal x h := (p.live x h).injective.comp (p.legal _ _)
  past x y h := by
    funext r
    rw [live_push]
    exact congrArg (p.live x _) ((p.bridge_spec x y h).1 r)

/-- Real cost plus remaining liability, net of the current replay. -/
def balance (x : Fin n → X) (h : n ≤ Fintype.card S) :=
  cost v x (p.rule.run x h) + potential v (p.play x h) (p.live x h) - cost v x (p.play x h)

theorem balance_step (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.balance (push y x) h ≤ p.balance x (Nat.le_of_succ_le h) +
      if budget v x = budget v (push y x) then 0
      else 2 * cost v x (p.play x (Nat.le_of_succ_le h)) := by
  let a := p.play (push y x) h
  let e := p.live (push y x) h
  have ht := potential_trans v (a := Fin.tail a) (p.bridge_spec x y h).1
    (p.live x (Nat.le_of_succ_le h))
  rw [← live_push] at ht
  have hi : a 0 ∉ used (Fin.tail a) := by
    apply (inj_push (a := Fin.tail a) (i := a 0)).mp ?_ |>.1
    rw [push, Fin.cons_self_tail]
    exact p.legal _ _
  have hpay := potential_push v (Fin.tail a) e hi
  rw [push, Fin.cons_self_tail] at hpay
  have hd := dist_triangle y (v (a 0)) (v (e (a 0)))
  unfold balance
  rw [tail_cost, p.rule.past, tail_cost]
  change dist y (v (e (a 0))) + _ + potential v a e - (dist y (v (a 0)) + _) ≤ _
  have hb := (p.bridge_spec x y h).2
  change potential v (Fin.tail a) e ≤ _ at ht
  split
  · rename_i he
    rw [ite_eq_left he] at hb
    rw [p.stable x y h he] at hb ht hpay ⊢
    linarith
  · rename_i he
    rw [ite_eq_right he] at hb
    linarith

end Simulation
variable {C : ℝ}

/-- Prefix cost guarantee for a lottery of replays, including all work since time zero. -/
def SimulationBound (p : Lottery (Simulation v)) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    p.mean (fun r ↦ cost v x (r.play x h)) ≤ 2 * C * budget v x

variable [DecidableEq S] (p : Lottery (Simulation v)) (hc : 0 ≤ C) (hp : SimulationBound p C)
include hc hp

theorem mean_balance {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) :
    p.mean (fun r ↦ r.balance x h) ≤ 4 * C * budget v x := by
  induction x using Fin.consInduction with
  | elim0 =>
    have he : (fun r : Simulation v ↦ r.balance Fin.elim0 h) = fun _ ↦ (0 : ℝ) := by
      funext r
      simp [Simulation.balance, Simulation.live, potential, cost]
    rw [he, p.const]
    exact mul_nonneg (by positivity) ((opt_nonneg h).trans (le_budget v _ h))
  | cons y x ih =>
    have hs := Nat.le_of_succ_le h
    apply (p.mono fun r ↦ r.balance_step x y h).trans
    rw [p.add]
    specialize ih hs
    by_cases he : budget v x = budget v (push y x)
    · simp only [ite_eq_left he, p.const, add_zero]
      rw [← he]
      exact ih
    · simp only [ite_eq_right he, p.mul]
      have ht := (budget_step x y he).le
      linarith [hp x hs, mul_le_mul_of_nonneg_left ht hc]

/-- Uniform bounded-budget simulations imply an all-scale competitive rule. -/
theorem phase_reduction : Competitive v (p.map Simulation.rule) (12 * C) := by
  intro n x h
  change p.mean (fun r ↦ cost v x (r.rule.run x h)) ≤ _
  have hb := (budget_bounds v x h).2
  calc
    _ ≤ p.mean (fun r ↦ r.balance x h + cost v x (r.play x h)) := by
      apply p.mono
      intro r
      rw [Simulation.balance, sub_add_cancel]
      exact le_add_of_nonneg_right (potential_nonneg _ _ _)
    _ ≤ _ := by
      rw [p.add]
      linarith [mean_balance p hc hp x h, hp x h, mul_le_mul_of_nonneg_left hb hc]

end OnlineMetricMatching.RunningTime.Doubling
