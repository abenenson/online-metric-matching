module

public import OnlineMetricMatching.RunningTime.Machine
public import OnlineMetricMatching.RunningTime.DoublingReplay

/-!
# Strict overflow in the real RAM

Real register 32 holds the projected optimum and 64 holds the budget.
The reset command sets natural 64 to one exactly on strict overflow.
All other data registers survive, including the newly computed optimum.
This branch uses only exact comparison and addition.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Cmd
variable {k T : ℕ}

def resetCmd : Cmd :=
  branch (.realLE 32 64) (op (.zero 64))
    (seq (op (.add 64 32 32)) (op (.copyN 64 3)))

def resetResult (s : State) : State :=
  if s.real 64 < s.real 32 then
    { (s.putR 64 (s.real 32 + s.real 32)).putN 64 1 with ticks := s.ticks + 4 }
  else { s.putN 64 0 with ticks := s.ticks + 2 }

theorem reset_run (p : Ports k T) (s : State) (h : s.nat 3 = 1) :
    resetCmd.run p s = some (resetResult s) := by
  by_cases he : s.real 64 < s.real 32
  · simp [resetCmd,resetResult,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,State.putR,
      he,he.not_ge,h]
  simp [resetCmd,resetResult,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,he,
    le_of_not_gt he]

theorem reset_spec (p : Ports k T) (s : State) (h : s.nat 3 = 1) :
    ∃ t, resetCmd.run p s = some t ∧ t.ticks ≤ s.ticks + 4 ∧
      t.real 64 = reset (s.real 64) (s.real 32) ∧
      t.nat 64 = (if s.real 64 < s.real 32 then 1 else 0) ∧
      (∀ i, i ≠ 64 → t.real i = s.real i ∧ t.nat i = s.nat i) ∧
      t.draws = s.draws ∧ t.remaining = s.remaining := by
  refine ⟨_,reset_run p s h,?_⟩
  by_cases he : s.real 64 < s.real 32 <;>
    simp [resetResult,reset,he,State.putN,State.putR,two_mul] <;>
    intro i hi <;> simp [hi]

end OnlineMetricMatching.RunningTime.Doubling
