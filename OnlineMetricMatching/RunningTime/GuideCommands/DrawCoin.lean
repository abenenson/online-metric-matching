module

public import OnlineMetricMatching.RunningTime.Commands.Execution
public import OnlineMetricMatching.RunningTime.UniformCoins.ExponentialDraw

/-!
# Computing the exponential draw

With the positive rate and cached uniform in cells 96 and 97, the
straight-line command leaves the exact draw in real cell 100. The proof
checks the logarithm and division even at the two endpoints of the tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Function
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

lemma uniformToCoin_clamp (b z : ℝ) : uniformToCoin b (clamp z) = uniformToCoin b z := by
  unfold uniformToCoin
  rw [Tree.Plan.clamp_eq (show clamp z ∈ Set.Icc 0 1 from
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)]

namespace RAM
open Real
variable {k t : ℕ}

def drawCoin : Cmd :=
  .seq (.op (.cast 101 3)) <|
  .seq (.op (.cast 102 4)) <|
  .seq (.op (.sub 103 102 96)) <|
  .seq (.op (.exp 103 103)) <|
  .seq (.op (.sub 103 101 103)) <|
  .seq (.op (.mul 103 97 103)) <|
  .seq (.op (.sub 103 101 103)) <|
  .seq (.op (.log 103 103)) <|
  .seq (.op (.sub 103 102 103)) <|
  .op (.div 100 103 96)

theorem run_drawCoin (p : Ports k t) (s : State) (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0)
    {b z : ℝ} (hb : 0 < b) (hr : s.real 96 = b) (hz : s.real 97 = clamp z) :
    drawCoin.run p s = some
      (((((⟨s.nat,s.real,s.ticks + 19,s.draws,s.remaining⟩ : State).putR 101 1).putR 102 0).putR
        103 (-log (1 - clamp z * (1 - exp (-b))))).putR 100 (uniformToCoin b z)) := by
  simp [drawCoin,Cmd.run,Op.apply,State.tick,State.putR,h₁,h₀,hr,hz,
    sub_pos.mp (draw_arg_pos hb z),hb.ne',uniformToCoin,Nat.add_assoc]

theorem exec_drawCoin (p : Ports k t) (s : State) (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0)
    {b z : ℝ} (hb : 0 < b) (hr : s.real 96 = b) (hz : s.real 97 = clamp z) :
    Exec p drawCoin s 19 (fun r ↦ r.real 100 = uniformToCoin b z ∧
      r.nat = s.nat ∧ r.draws = s.draws ∧ r.remaining = s.remaining ∧
      ∀ i, i < 100 ∨ 103 < i → r.real i = s.real i) := by
  refine ⟨_,run_drawCoin p s h₁ h₀ hb hr hz,le_rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.putR]
  intro i hi
  simp [State.putR,Function.update_of_ne (show i ≠ 100 by omega),
    Function.update_of_ne (show i ≠ 101 by omega),Function.update_of_ne (show i ≠ 102 by omega),
    Function.update_of_ne (show i ≠ 103 by omega)]

end RAM

end OnlineMetricMatching.RunningTime
