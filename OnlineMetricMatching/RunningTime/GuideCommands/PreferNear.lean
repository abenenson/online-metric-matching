module

public import OnlineMetricMatching.RunningTime.GuideCommands.ReadColor

/-!
# Deterministic winner update

The first row always initializes the winner. A later row can replace it
only by improving the score or, at equal score, by strictly decreasing
the normalized distance. Exact ties retain the earlier row.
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
open Competition

def acceptRow : Cmd :=
  .seq (.op (.copyN 100 111)) <|
  .seq (.op (.copyR 106 105)) (.op (.copyR 107 104))

def keepRow : Cmd := .op (.copyN 100 100)

def preferNear : Cmd :=
  .branch (.natLE 111 4) acceptRow <|
  .branch (.realLE 105 106)
    (.branch (.realLE 106 105)
      (.branch (.realLE 107 104) keepRow acceptRow) acceptRow)
    keepRow

def prefers (s : State) :=
  winsTest (s.nat 111) (s.real 105) (s.real 104) (s.real 106) (s.real 107)

def bestAfter (s z : State) : Prop :=
  z.nat 100 = (if prefers s then s.nat 111 else s.nat 100) ∧
  z.real 106 = (if prefers s then s.real 105 else s.real 106) ∧
  z.real 107 = (if prefers s then s.real 104 else s.real 107) ∧ Keeps s z 100 107

lemma run_accept (p : Ports k t) (s : State) (h : prefers s) :
    Exec p acceptRow s 5 (bestAfter s) := by
  unfold Exec
  simp [acceptRow,Cmd.run,Op.apply,State.tick,State.putR,State.putN,Nat.add_assoc,bestAfter,h]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 100 by omega),
      Function.update_of_ne (show a ≠ 106 by omega),
      Function.update_of_ne (show a ≠ 107 by omega)]

lemma run_keep (p : Ports k t) (s : State) (h : ¬ prefers s) :
    Exec p keepRow s 5 (bestAfter s) := by
  unfold Exec
  simp [keepRow,Cmd.run,Op.apply,State.tick,State.putN,bestAfter,h]
  exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma bestAfter.untick {s z : State} (he : bestAfter s.tick z) : bestAfter s z :=
  ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.untick⟩

theorem run_preferNear (p : Ports k t) (s : State) (h₀ : s.nat 4 = 0) :
    Exec p preferNear s 9 (bestAfter s) := by
  apply Exec.weaken (A := 1+(1+(1+(1+5)))) _ le_rfl
  apply Exec.branch
  · intro h
    have ha : prefers s.tick := Or.inl (show s.nat 111 = 0 from by
      change s.nat 111 ≤ s.nat 4 at h
      omega)
    exact ((run_accept p s.tick ha).post fun _ he ↦ he.untick).weaken (by omega)
  intro h
  change ¬s.nat 111 ≤ s.nat 4 at h
  have hn : s.nat 111 ≠ 0 := by omega
  apply Exec.branch
  · intro hle
    change s.real 105 ≤ s.real 106 at hle
    apply Exec.branch
    · intro hge
      change s.real 106 ≤ s.real 105 at hge
      apply Exec.branch
      · intro hw
        change s.real 107 ≤ s.real 104 at hw
        have ha : ¬prefers s := by simp [prefers,winsTest,hn,hge.not_gt,hw.not_gt]
        exact (run_keep p s.tick.tick.tick.tick ha).post fun _ he ↦ he.untick.untick.untick.untick
      intro hw
      change ¬s.real 107 ≤ s.real 104 at hw
      have ha : prefers s := Or.inr (Or.inr ⟨le_antisymm hle hge,lt_of_not_ge hw⟩)
      exact (run_accept p s.tick.tick.tick.tick ha).post fun _ he ↦ he.untick.untick.untick.untick
    intro hge
    have ha : prefers s := Or.inr (Or.inl (lt_of_not_ge hge))
    exact ((run_accept p s.tick.tick.tick ha).post fun _ he ↦
      he.untick.untick.untick).weaken (by omega)
  intro hle
  change ¬s.real 105 ≤ s.real 106 at hle
  have ha : ¬prefers s := by simp [prefers,winsTest,hn,(lt_of_not_ge hle).not_gt,
    (lt_of_not_ge hle).ne']
  exact ((run_keep p s.tick.tick ha).post fun _ he ↦ he.untick.untick).weaken (by omega)

end RAM

end OnlineMetricMatching.RunningTime
