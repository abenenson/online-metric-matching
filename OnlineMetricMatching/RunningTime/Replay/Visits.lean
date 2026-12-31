module

public import OnlineMetricMatching.RunningTime.DoublingReplay
public import OnlineMetricMatching.RunningTime.PathOperations

/-!
# Online reset scheduling and replay visits

The scheduler receives one projected distance row at a time. Its state
contains the prefix optimizer and current budget, updated by one strict
comparison and at most one doubling. A reset replays only the past, and
the triggering row is charged exactly once as a live visit.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Paths Paths.Work
variable {n k : ℕ} {X : Type} [MetricSpace X] (v : Fin k → X)

def starts : {n : ℕ} → (Fin n → X) → ℕ
  | 0, _ => 0
  | _ + 1, x => starts (Fin.tail x) + if budget v (Fin.tail x) = budget v x then 0 else 1

def visits : {n : ℕ} → (Fin n → X) → ℕ
  | 0, _ => 0
  | n + 1, x => visits (Fin.tail x) + 1 +
      if budget v (Fin.tail x) = budget v x then 0 else n

lemma schedule_bound (x : Fin n → X) :
    starts v x ≤ n ∧ visits v x ≤ n * n := by
  induction n with
  | zero => simp [starts,visits]
  | succ n ih =>
    obtain ⟨hs,hv⟩ := ih (Fin.tail x)
    rw [starts,visits]
    split <;> constructor <;> linarith

theorem visit_bound (x : Fin n → X) (h : n ≤ k) : visits v x ≤ k^2 :=
  (schedule_bound v x).2.trans (by rw [sq]; exact Nat.mul_le_mul h h)

def schedule : {n : ℕ} → (Fin n → X) → Run (Option (Snapshot n k × ℝ))
  | 0, _ => pureCost 2 4 (some (⟨Fin.elim0,Fin.elim0,0⟩,0))
  | _+1, x => thenDo (schedule (Fin.tail x)) fun p ↦
      match p with
      | none => pureCost 0 2 none
      | some (q,H) =>
        thenDo (arrive (ordinary v ∘ Fin.tail x) (ordinary v (x 0)) q) fun next ↦
          pureCost 5 7 (next.map fun q' ↦ (q',reset H q'.amount))

lemma schedule_value (x : Fin n → X) (h : n ≤ k) :
    (schedule v x).value = some (snapshot (ordinary v ∘ x) h,budget v x) := by
  induction x using Fin.consInduction with
  | elim0 => simp [schedule,snapshot,optimize,start,score,pureCost,budget]
  | @cons n y x ih =>
    have hn : n+1 ≤ Fintype.card (Fin k) := by simpa
    have hh := arrive_value (ordinary v ∘ x) (ordinary v y) h
    rw [schedule,budget_push,← Paths.prefixCost_eq v (push y x) hn]
    simp only [thenDo,Fin.tail_cons,Fin.cons_zero,ih (Nat.le_of_succ_le h),hh,pureCost,
      Option.map_some,Fin.comp_cons]
    unfold push
    rw [← Fin.comp_cons]
    rfl

lemma schedule_steps (x : Fin n → X) (h : n ≤ k) :
    (schedule v x).steps ≤ 6 + n * (128 * (k+1)^4 + 12) := by
  induction n with
  | zero => simp [schedule,pureCost,Run.steps]
  | succ n ih =>
    rw [schedule,then_steps,schedule_value _ _ (Nat.le_of_succ_le h),
      add_mul n,one_mul,← add_assoc]
    apply Nat.add_le_add (ih _ (Nat.le_of_succ_le h))
    rw [then_steps]
    exact Nat.add_le_add_right (arrive_steps _ _ _ h) 12

theorem schedule_correct (x : Fin n → X) (h : n ≤ k) :
    (schedule v x).value = some (snapshot (ordinary v ∘ x) h,budget v x) ∧
      (schedule v x).steps ≤ 146 * (k+1)^5 ∧ visits v x ≤ k^2 := by
  refine ⟨schedule_value v x h,(schedule_steps v x h).trans ?_,visit_bound v x h⟩
  have hm := Nat.mul_le_mul_right (128 * (k+1)^4 + 12) h
  have hp := Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 1 ≤ 5 by decide)
  rw [pow_one] at hp
  linarith [Nat.one_le_pow 4 (k+1) (by omega)]

end OnlineMetricMatching.RunningTime.Doubling
