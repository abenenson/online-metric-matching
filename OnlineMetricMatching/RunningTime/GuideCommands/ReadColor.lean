module

public import OnlineMetricMatching.RunningTime.GuideCommands.ColorRate

/-!
# From a row color to its cached uniform

One indirect lookup obtains the center color. Add it to the first
address of its family and read the cached uniform. The iteration cost
of this addition depends only on the color number.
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

def readColor : Cmd :=
  .seq (.op (.loadN 101 110)) <|
  .seq (add 102 108 101) (.op (.loadR 97 102))

def colorDraw := Cmd.seq readColor drawCoin

lemma run_readColor (p : Ports k t) (s : State) (hc : s.nat (s.nat 110) ≤ k) :
    Exec p readColor s (7+2*k) (fun z ↦
      z.real 97 = s.real (s.nat 108 + s.nat (s.nat 110)) ∧
      z.nat 100 = s.nat 100 ∧ Keeps s z 97 102) := by
  unfold Exec
  simp [readColor,Cmd.run,Op.apply,run_add _ _ 102 108 101 (by decide),
    State.tick,advance,State.putN,State.putR,Nat.add_assoc]
  refine ⟨by omega,?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 97 by omega),
      Function.update_of_ne (show a ≠ 101 by omega),
      Function.update_of_ne (show a ≠ 102 by omega)]

lemma run_colorDraw (p : Ports k t) (s : State) (hc : s.nat (s.nat 110) ≤ k)
    (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) {b a : ℝ}
    (hb : 0 < b) (hr : s.real 96 = b)
    (ha : s.real (s.nat 108 + s.nat (s.nat 110)) = clamp a) :
    Exec p colorDraw s (27+2*k) (fun z ↦
      z.real 100 = uniformToCoin b a ∧ z.nat 100 = s.nat 100 ∧ Keeps s z 97 103) := by
  apply Exec.weaken (A := 1+(7+2*k)+19) _ (by omega)
  apply Exec.seq (run_readColor p s.tick hc)
  rintro w ⟨hw,hn,hf⟩
  apply (exec_drawCoin p w ((hf.nat 3 (by omega)).trans h₁)
    ((hf.nat 4 (by omega)).trans h₀) hb ((hf.real 96 (by omega)).trans hr) (hw.trans ha)).post
  rintro z ⟨hz,he,hd,hq,ht⟩
  exact ⟨hz,(congrFun he 100).trans hn,(hf.untick.widen le_rfl (by omega)).trans
    ⟨fun i _ ↦ congrFun he i, fun i h ↦ ht i (by omega),hd,hq⟩⟩

def scoreColor : Cmd :=
  .seq colorDraw <|
  .seq (.op (.loadR 104 110)) (.op (.sub 105 104 100))

theorem run_scoreColor (p : Ports k t) (s : State) (hc : s.nat (s.nat 110) ≤ k)
    (hs : 256 ≤ s.nat 110) (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) {b a : ℝ}
    (hb : 0 < b) (hr : s.real 96 = b)
    (ha : s.real (s.nat 108 + s.nat (s.nat 110)) = clamp a) :
    Exec p scoreColor s (31+2*k) (fun z ↦
      z.real 105 = s.real (s.nat 110) - clamp (uniformToCoin b a) ∧
      z.real 104 = s.real (s.nat 110) ∧ z.nat 100 = s.nat 100 ∧ Keeps s z 97 105) := by
  apply Exec.weaken (A := 1+(27+2*k)+3) _ (by omega)
  apply Exec.seq (run_colorDraw p s.tick hc h₁ h₀ hb hr ha)
  rintro w ⟨hw,hn,hf⟩
  unfold Exec
  simp [Cmd.run,Op.apply,State.tick,State.putR,Nat.add_assoc,hw,hn,
    hf.untick.nat 110 (by omega),hf.untick.real (s.nat 110) (by omega),
    Tree.Plan.clamp_eq (uniformToCoin_mem hb a)]
  refine (hf.untick.widen le_rfl (show 103 ≤ 105 by omega)).trans ?_
  refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
  intro i hi
  simp only [Function.update_of_ne (show i ≠ 104 by omega),
    Function.update_of_ne (show i ≠ 105 by omega)]

end RAM

end OnlineMetricMatching.RunningTime
