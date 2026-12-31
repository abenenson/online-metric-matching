module

public import OnlineMetricMatching.RunningTime.GuideCommands.CenterRows

/-!
# Fixed-cost comparisons in a center scan

Compare colors only within a group. A discount of one applies exactly
when both natural keys agree. The first iteration installs its value
unconditionally, so no artificial lower or upper sentinel is needed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}

def minR (d a b : ℕ) : Cmd :=
  .branch (.realLE a b) (.op (.copyR d a)) (.op (.copyR d b))

def maxR (d a b : ℕ) : Cmd :=
  .branch (.realLE a b) (.op (.copyR d b)) (.op (.copyR d a))

lemma run_minR (p : Ports k t) (s : State) (d a b : ℕ) :
    (minR d a b).run p s = some (s.tick.tick.putR d (min (s.real a) (s.real b))) := by
  simp [minR,Cmd.run,Op.apply,Test.holds,min_def,State.tick]
  by_cases h : s.real a ≤ s.real b <;> simp [h]

lemma run_maxR (p : Ports k t) (s : State) (d a b : ℕ) :
    (maxR d a b).run p s = some (s.tick.tick.putR d (max (s.real a) (s.real b))) := by
  simp [maxR,Cmd.run,Op.apply,Test.holds,max_def,State.tick]
  by_cases h : s.real a ≤ s.real b <;> simp [h]

def firstMin (i d a : ℕ) : Cmd :=
  .branch (.natLE i 4) (minR d a a) (minR d d a)

def firstMax (i d a : ℕ) : Cmd :=
  .branch (.natLE i 4) (maxR d a a) (maxR d d a)

lemma run_firstMin (p : Ports k t) (s : State) (i d a : ℕ) :
    (firstMin i d a).run p s = some (s.tick.tick.tick.putR d
      (if s.nat i ≤ s.nat 4 then s.real a else min (s.real d) (s.real a))) := by
  rw [firstMin,Cmd.run,Test.holds]
  split <;> simp [run_minR,State.tick]

lemma run_firstMax (p : Ports k t) (s : State) (i d a : ℕ) :
    (firstMax i d a).run p s = some (s.tick.tick.tick.putR d
      (if s.nat i ≤ s.nat 4 then s.real a else max (s.real d) (s.real a))) := by
  rw [firstMax,Cmd.run,Test.holds]
  split <;> simp [run_maxR,State.tick]

def equalN (a b : ℕ) (yes no : Cmd) : Cmd :=
  .branch (.natLE a b) (.branch (.natLE b a) yes no) (.branch (.natLE b a) no no)

lemma run_equalN (p : Ports k t) (s : State) (a b : ℕ) (yes no : Cmd) :
    (equalN a b yes no).run p s =
    if s.nat a = s.nat b then yes.run p s.tick.tick else no.run p s.tick.tick := by
  simp [equalN,Cmd.run,Test.holds,State.tick]
  rcases lt_trichotomy (s.nat a) (s.nat b) with h|h|h
  · simp [h.le,h.not_ge,h.ne]
  · simp [h]
  simp [h.le,h.not_ge,h.ne']

def discount : Cmd :=
  let no := Cmd.op (.cast 102 4)
  equalN 111 112 (equalN 102 110 (.op (.cast 102 3)) no) (equalN 102 110 no no)

lemma run_discount (p : Ports k t) (s : State) :
    discount.run p s = some (s.tick.tick.tick.tick.tick.putR 102
      (if s.nat 111 = s.nat 112 ∧ s.nat 102 = s.nat 110 then (s.nat 3 : ℝ) else s.nat 4)) := by
  simp [discount,run_equalN,Cmd.run,Op.apply,State.tick]
  split_ifs <;> first | rfl | tauto

end RAM

end OnlineMetricMatching.RunningTime
