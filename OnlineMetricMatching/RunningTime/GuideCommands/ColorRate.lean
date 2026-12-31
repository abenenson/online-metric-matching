module

public import OnlineMetricMatching.RunningTime.GuideCommands.Center
public import OnlineMetricMatching.RunningTime.GuideCommands.ColorAddress

/-!
# Rate and first row for the winning scan

Compute the shared exponential rate once, from the rounded growth
bound and the palette size. Both logarithms have positive arguments.
The remaining initialization sets the count and traversal registers.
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

open Real

def colorRate : Cmd :=
  .seq (.op (.cast 100 3)) <|
  .seq (.op (.add 100 100 100)) <|
  .seq (.op (.add 101 100 100)) <|
  .seq (.op (.mul 102 101 101)) <|
  .seq (.op (.mul 103 102 101)) <|
  .seq (.op (.add 102 102 102)) <|
  .seq (.op (.add 103 103 102)) <|
  .seq (.op (.add 103 103 101)) <|
  .seq (.op (.cast 96 164)) <|
  .seq (.op (.log 96 96)) <|
  .seq (.op (.mul 96 103 96)) <|
  .seq (.op (.cast 102 98)) <|
  .seq (.op (.log 102 102)) <|
  .seq (.op (.mul 102 100 102)) <|
  .op (.add 96 96 102)

lemma run_colorRate (p : Ports k t) (s : State) {n : ℕ}
    (h₁ : s.nat 3 = 1) (hK : s.nat 164 = 10 + bits k)
    (hp : 1 ≤ n) (hn : s.nat 98 = n) :
    Exec p colorRate s 29 (fun z ↦ z.real 96 = rate k n ∧ z.nat = s.nat ∧ Keeps s z 96 103) := by
  have hx : (s.nat 164 : ℝ) = K k := by simp [hK,K]
  unfold Exec
  simp [colorRate,Cmd.run,Op.apply,State.tick,State.putR,h₁,hx,hn,
    show 0 < s.nat 164 by omega,show 0 < n by omega,Nat.add_assoc]
  refine ⟨?_,⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩⟩
  · unfold rate
    ring
  intro a ha
  simp only [Function.update_of_ne (show a ≠ 96 by omega),
    Function.update_of_ne (show a ≠ 100 by omega),Function.update_of_ne (show a ≠ 101 by omega),
    Function.update_of_ne (show a ≠ 102 by omega),Function.update_of_ne (show a ≠ 103 by omega)]

def startColors : Cmd :=
  .seq (.op (.loadN 109 97)) <|
  .seq (.op (.succ 110 97)) <|
  .seq (.op (.succ 110 110)) <|
  .op (.zero 111)

variable {A : Row}

lemma run_startColors (p : Ports k t) (s : State) (ha : A.Read s (s.nat 97)) :
    Exec p startColors s 7 (fun z ↦ z.nat 109 = A.len ∧ z.nat 110 = s.nat 97 + 2 ∧
      z.nat 111 = 0 ∧ z.real = s.real ∧ Keeps s z 109 111) := by
  unfold Exec
  simp [startColors,Cmd.run,Op.apply,State.tick,State.putN,Nat.add_assoc,ha.len]
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro a ha
  simp only [Function.update_of_ne (show a ≠ 109 by omega),
    Function.update_of_ne (show a ≠ 110 by omega),Function.update_of_ne (show a ≠ 111 by omega)]

def prepareColors : Cmd := .seq colorRate (.seq colorAddress startColors)

theorem run_prepareColors (p : Ports k t) (s : State) {n : ℕ}
    (h₁ : s.nat 3 = 1) (hK : s.nat 164 = 10 + bits k) (hp : 1 ≤ n) (hn : s.nat 98 = n)
    (ha : A.Read s (s.nat 97)) (hb : s.nat 5 = 256) (hk : s.nat 8 = k+1)
    (he : s.nat 96 = j) (hj : j < Layout.stride k) (hg : A.tag < Layout.stride k) :
    Exec p prepareColors s (38 + addressCost k) (fun z ↦ z.nat 109 = A.len ∧
      z.nat 110 = s.nat 97 + 2 ∧ z.nat 111 = 0 ∧ z.real 96 = rate k n ∧
      z.nat 108 = colorBase k j A.tag ∧ Keeps s z 96 111) := by
  apply Exec.weaken (A := 1+29+(1+addressCost k+7)) _ (by omega)
  apply Exec.seq (run_colorRate p s.tick h₁ hK hp hn)
  rintro w ⟨hr,hw,hf⟩
  have hw' : w.tick.nat = s.nat := hw
  have hwa : A.Read w.tick (w.tick.nat 97) := by
    rw [hw']
    exact ha.keep hf.untick.tick (by omega)
  apply Exec.seq (run_colorAddress p w.tick hwa (hw' ▸ hb) (hw' ▸ hk) (hw' ▸ he) hj hg)
  rintro v ⟨hv,ht⟩
  have he' := (ht.nat 97 (by omega)).trans (congrFun hw' 97)
  have hu := (hf.untick.widen le_rfl (show 103 ≤ 108 by omega)).trans
    (ht.untick.widen (by omega) le_rfl)
  have hva : A.Read v (v.nat 97) := by
    rw [he']
    exact ha.keep hu (by omega)
  apply (run_startColors p v hva).post
  rintro z ⟨hl,hc,hi,hz,hz'⟩
  exact ⟨hl,by rw [hc,he'],hi,(congrFun hz 96).trans ((ht.real 96 (by omega)).trans hr),
    (hz'.nat 108 (by omega)).trans hv,
    (hu.widen le_rfl (by omega)).trans (hz'.widen (by omega) le_rfl)⟩

end RAM

end OnlineMetricMatching.RunningTime
