module

public import OnlineMetricMatching.RunningTime.Guarantee
import Mathlib.Tactic.FinCases

/-!
# A two-copy test of the online driver

Draw U during setup. On the first arrival choose copy 0 if its distance is
at most (1 + U) times the distance to copy 1. Save the other label in cell 3
for the second arrival. The two labels may occupy the same point.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Example

open Cmd

def twoCopies : Program where
  setup :=
    seq (op (.succ 1 1)) <|
    seq (op (.draw 2)) <|
    seq (op (.cast 3 1)) (op (.add 2 3 2))
  respond :=
    branch (.natLE 1 2) (op (.copyN 0 3)) <|
    seq (op (.request 0 2)) <|
    seq (op (.request 1 1)) <|
    seq (op (.mul 1 2 1)) <|
    seq (op (.succ 2 2)) <|
    branch (.realLE 0 1)
      (seq (op (.zero 0)) (op (.copyN 3 1)))
      (seq (op (.copyN 0 1)) (op (.zero 3)))

variable {X : Type} [MetricSpace X] (v : Fin 2 → X) (ω : Tape 27)

def pick (x : X) : Fin 2 :=
  if dist x (v 0) ≤ (1 + max 0 (min 1 (ω 0))) * dist x (v 1) then 0 else 1

def labels : {n : ℕ} → (Fin n → X) → Fin n → Fin 2
  | 0, _ => Fin.elim0
  | 1, x => fun _ ↦ pick v ω (x 0)
  | _ + 2, x => Fin.cons (pick v ω (x 1)).rev (fun _ ↦ pick v ω (x 1))

def rule : Rule X (Fin 2) where
  run x _ := labels v ω x
  legal := by
    intro n x h
    rw [Fintype.card_fin] at h
    match n with
    | 0 => exact Function.injective_of_subsingleton _
    | 1 => exact Function.injective_of_subsingleton _
    | 2 =>
      have hi : ∀ a : Fin 2, Function.Injective
          (Fin.cons a.rev (fun _ : Fin 1 ↦ a) : Fin 2 → Fin 2) := by decide
      exact hi (pick v ω (x 1))
    | _ + 3 => omega
  past := by
    intro n x y h
    rw [Fintype.card_fin] at h
    match n with
    | 0 => exact funext fun i ↦ Fin.elim0 i
    | 1 => simp [labels, push]
    | _ + 2 => omega

/-- Exact total ticks on each feasible history length, including loading k. -/
def ticks : ℕ → ℕ
  | 0 => 8
  | 1 => 23
  | _ + 2 => 27

theorem run_exact {n : ℕ} (x : Fin n → X) (h : n ≤ 2) :
    ∃ s : State, twoCopies.run v ω x = some (s, fun i ↦ (labels v ω x i).val) ∧
      s.ticks = ticks n := by
  match n with
  | 0 =>
    simp [Program.run, twoCopies, initial, Cmd.run, Op.apply, State.tick, State.putN,
      State.putR, ticks, funext_iff]
  | 1 =>
    by_cases he : dist (x 0) (v 0) ≤ (1 + max 0 (min 1 (ω 0))) * dist (x 0) (v 1) <;>
      simp [Program.run, Program.arrive, twoCopies, initial, Cmd.run, Op.apply, Test.holds,
        State.tick, State.putN, State.putR, ticks, labels, pick, Function.update, he] <;>
      funext i <;> fin_cases i <;> rfl
  | 2 =>
    by_cases he : dist (x 1) (v 0) ≤ (1 + max 0 (min 1 (ω 0))) * dist (x 1) (v 1) <;>
      simp [Program.run, Program.arrive, twoCopies, initial, Cmd.run, Op.apply, Test.holds,
        State.tick, State.putN, State.putR, ticks, labels, pick, Function.update, Fin.tail, he] <;>
      funext i <;> fin_cases i <;> rfl
  | _ + 3 => omega

theorem realizes : Realizes twoCopies v ω (rule v ω) := by
  intro n x h
  rw [Fintype.card_fin] at h
  obtain ⟨s, hs, ht⟩ := run_exact v ω x h
  exact ⟨s, hs, ht.le.trans (by unfold ticks; split <;> decide)⟩

end OnlineMetricMatching.RunningTime.Example
