module

public import OnlineMetricMatching.RunningTime.GuideCommands.Comparisons

/-!
# Two minima in one center pass

For a fixed competing color the first row is scanned once. At each
center the command updates the minimum with no discount and the minimum
with a unit discount. It uses the color only when both group tags match.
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

def netStep : Cmd :=
  .seq (.op (.loadN 102 100)) <|
  .seq (.op (.loadR 103 100)) <|
  .seq discount <|
  .seq (.op (.sub 104 103 102)) <|
  .seq (firstMin 101 100 103) <|
  .seq (firstMin 101 101 104) <|
  .seq (.op (.succ 100 100)) <|
  .op (.succ 101 101)

def netStart : Cmd :=
  .seq (.op (.loadN 103 117)) <|
  .seq (.op (.succ 100 117)) <|
  .seq (.op (.succ 100 100)) <|
  .seq (.op (.zero 101)) <|
  .seq (.op (.cast 100 4)) <|
  .op (.cast 101 4)

def netPass := Cmd.seq netStart (.loop 103 netStep)

def netInv (A : Row) (s : State) (i : ℕ) (r : State) :=
  r.nat 100 = s.nat 117 + 2 + i ∧ r.nat 101 = i ∧ r.nat 103 = A.len ∧
  r.real 100 = foldMin (A.score (s.nat 112) (s.nat 110) 0) i ∧
  r.real 101 = foldMin (A.score (s.nat 112) (s.nat 110) 1) i ∧ Keeps s r 100 104

variable {A : Row}

lemma start_net (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (h₀ : s.nat 4 = 0) : Exec p netStart s.tick 11 (netInv A s 0) := by
  unfold Exec
  simp [netStart,Cmd.run,Op.apply,State.tick,State.putN,State.putR,netInv,h₀,ha.len,foldMin,
    Nat.add_assoc]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 100 by omega),
      Function.update_of_ne (show a ≠ 101 by omega),
      Function.update_of_ne (show a ≠ 103 by omega)]

lemma step_net (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (h₀ : s.nat 4 = 0) (h₁ : s.nat 3 = 1) (hg : s.nat 111 = A.tag)
    (i : ℕ) (hi : i < A.len) (r : State) (hr : netInv A s i r) :
    Exec p netStep r.tick 23 (netInv A s (i+1)) := by
  rcases hr with ⟨hc,hn,hl,hx,hy,hf⟩
  have hm := ha.keep hf (by omega)
  have h₂ := (hf.nat 111 (by omega)).trans hg
  have h₃ := (hf.nat 3 (by omega)).trans h₁
  have h₄ := (hf.nat 4 (by omega)).trans h₀
  have hd := hm.gap i hi
  have he := hm.color i hi
  unfold Exec
  simp [netStep,Cmd.run,Op.apply,run_discount,run_firstMin,State.tick,State.putN,State.putR,
    netInv,hc,hn,hl,hx,hy,h₂,h₃,h₄,hf.nat 112 (by omega),hf.nat 110 (by omega),hd,he,
    foldMin_step,Row.score]
  refine ⟨rfl,?_⟩
  apply hf.trans
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 100 by omega),
      Function.update_of_ne (show a ≠ 101 by omega),
      Function.update_of_ne (show a ≠ 102 by omega),
      Function.update_of_ne (show a ≠ 103 by omega),
      Function.update_of_ne (show a ≠ 104 by omega)]

theorem run_netPass (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (h₀ : s.nat 4 = 0) (h₁ : s.nat 3 = 1) (hg : s.nat 111 = A.tag) :
    Exec p netPass s (13 + 24 * A.len) (fun r ↦
      r.real 100 = A.scan (s.nat 112) (s.nat 110) 0 ∧
      r.real 101 = A.scan (s.nat 112) (s.nat 110) 1 ∧ Keeps s r 100 104) := by
  apply Exec.weaken (A := 1+11+(1+A.len+A.len*23)) _ (by omega)
  apply Exec.seq (start_net p s ha h₀)
  intro r hr
  have hi : netInv A s 0 r.tick := by
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,
      hr.2.2.2.2.2.trans ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩⟩
  exact (Exec.loop_const _ _ hr.2.2.1 hi (step_net p s ha h₀ h₁ hg)).post
    fun _ h ↦ h.2.2.2

end RAM

end OnlineMetricMatching.RunningTime
