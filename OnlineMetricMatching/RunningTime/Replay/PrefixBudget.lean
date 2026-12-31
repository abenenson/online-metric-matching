module

public import OnlineMetricMatching.RunningTime.Paths.PrefixGuide
public import OnlineMetricMatching.DistanceReduction.ReplayCost

/-!
# Prefix budgets without a magnitude search

The reset rule compares the new prefix optimum with the stored budget.
Only a strict overflow starts a new phase. The triggering arrival belongs
to that phase. At zero the budget stays zero, including the empty prefix.
The history definition agrees with updating from the path optimizer.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

variable {X S : Type} [MetricSpace X] [Fintype S] {n k : ℕ} {v : S → X}

def reset (H Q : ℝ) := if H < Q then 2 * Q else H

def budget (v : S → X) : {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 0
  | _+1, x => reset (budget v (Fin.tail x)) (opt v x)

omit [Fintype S] in
lemma budget_push (v : S → X) (x : Fin n → X) (y : X) :
    budget v (push y x) = reset (budget v x) (opt v (push y x)) := by
  rw [budget]
  simp [push]

theorem budget_update (v : Fin k → X) (x : Fin n → X) (y : X)
    (h : n+1 ≤ Fintype.card (Fin k)) :
    budget v (push y x) = reset (budget v x) (Paths.prefixCost v (push y x) h) := by
  rw [budget_push,Paths.prefixCost_eq]

theorem budget_bounds (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    opt v x ≤ budget v x ∧ budget v x ≤ 2 * opt v x := by
  induction x using Fin.consInduction with
  | elim0 =>
    obtain ⟨a,_,he,_⟩ := exists_optimal v Fin.elim0 h
    simp [← he,cost,budget]
  | cons y x ih =>
    have ht := opt_mono (v := v) x y h
    have hn := opt_nonneg (v := v) (x := push y x) h
    obtain ⟨_,hu⟩ := ih (Nat.le_of_succ_le h)
    rw [budget_push,reset]
    split <;> constructor <;> linarith

lemma le_budget (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    opt v x ≤ budget v x := (budget_bounds v x h).1

omit [Fintype S] in
lemma budget_step (x : Fin n → X) (y : X)
    (he : budget v x ≠ budget v (push y x)) :
    2 * budget v x < budget v (push y x) := by
  rw [budget_push,reset] at he ⊢
  split at he
  · next ht => rw [ite_eq_left ht]; linarith
  exact (he rfl).elim

def phaseSum (v : S → X) : {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 0
  | _+1, x => phaseSum v (Fin.tail x) +
      if budget v (Fin.tail x) = budget v x then 0 else budget v x

theorem phase_sum (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    phaseSum v x ≤ 4 * opt v x := by
  suffices phaseSum v x ≤ 2 * budget v x by linarith [(budget_bounds v x h).2]
  induction x using Fin.consInduction with
  | elim0 => simp [phaseSum,budget]
  | cons y x ih =>
    specialize ih (Nat.le_of_succ_le h)
    rw [phaseSum,Fin.tail_cons]
    split
    · next he => rw [add_zero,← he]; exact ih
    next he => linarith [budget_step x y he]

end OnlineMetricMatching.RunningTime.Doubling
