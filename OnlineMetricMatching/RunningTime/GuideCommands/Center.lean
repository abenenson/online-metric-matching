module

public import OnlineMetricMatching.RunningTime.GuideCommands.NetPass

/-!
# The two endpoint values of one center

Against each subtracting center, the net pass provides two endpoints.
These fix the breakpoint and the value there. Compare the breakpoint
and the full unit discount, then accumulate the larger score.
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

def centerLoad : Cmd := .seq (.op (.loadN 110 113)) (.op (.loadR 114 113))

def scorePeak : Cmd :=
  .seq (.op (.cast 102 3)) <|
  .seq (.op (.add 103 101 102)) <|
  .seq (.op (.sub 103 103 100)) <|
  .seq (.op (.sub 103 114 103)) <|
  .seq (.op (.mul 103 116 103)) <|
  .seq (.op (.mul 104 115 100)) <|
  .seq (.op (.sub 103 104 103)) <|
  .seq (.op (.sub 104 114 102)) <|
  .seq (.op (.mul 104 116 104)) <|
  .seq (.op (.mul 105 115 101)) <|
  .seq (.op (.sub 104 105 104)) <|
  maxR 106 103 104

lemma run_peak (p : Ports k t) (s : State) (h₁ : s.nat 3 = 1) :
    Exec p scorePeak s 24 (fun z ↦ z.real 106 =
      peak (s.real 115) (s.real 116) (s.real 114) (s.real 100) (s.real 101) ∧
      Keeps s z 102 106) := by
  unfold Exec
  simp [scorePeak,Cmd.run,Op.apply,run_maxR,State.tick,State.putR,h₁,peak,Nat.add_assoc]
  refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
  intro a ha
  simp only [Function.update_of_ne (show a ≠ 102 by omega),
    Function.update_of_ne (show a ≠ 103 by omega),Function.update_of_ne (show a ≠ 104 by omega),
    Function.update_of_ne (show a ≠ 105 by omega),Function.update_of_ne (show a ≠ 106 by omega)]

def centerStep : Cmd := .seq centerLoad (.seq netPass scorePeak)

lemma Keeps.tick {s r : State} {l h : ℕ} (a : Keeps s r l h) : Keeps s r.tick l h :=
  ⟨a.nat,a.real,a.draws,a.remaining⟩

lemma Keeps.untick {s r : State} {l h : ℕ} (a : Keeps s.tick r l h) : Keeps s r l h :=
  ⟨a.nat,a.real,a.draws,a.remaining⟩

lemma center_load (p : Ports k t) (s : State) :
    Exec p centerLoad s.tick 3 (fun z ↦ z.nat 110 = s.nat (s.nat 113) ∧
      z.real 114 = s.real (s.nat 113) ∧ Keeps s z 110 114 ∧
      z.nat 111 = s.nat 111 ∧ z.nat 112 = s.nat 112 ∧ z.nat 113 = s.nat 113 ∧
      z.nat 114 = s.nat 114 ∧ z.real 113 = s.real 113) := by
  unfold Exec
  simp [centerLoad,Cmd.run,Op.apply,State.tick,State.putR,State.putN,Nat.add_assoc]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 110 by omega),
      Function.update_of_ne (show a ≠ 114 by omega)]

variable {A B : Row}

lemma run_center (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (h₀ : s.nat 4 = 0) (h₁ : s.nat 3 = 1) (hg : s.nat 111 = A.tag) :
    Exec p centerStep s (42 + 24 * A.len) (fun z ↦ z.real 106 =
      peak (s.real 115) (s.real 116) (s.real (s.nat 113))
        (A.scan (s.nat 112) (s.nat (s.nat 113)) 0)
        (A.scan (s.nat 112) (s.nat (s.nat 113)) 1) ∧
      Keeps s z 100 114 ∧ z.nat 111 = s.nat 111 ∧ z.nat 112 = s.nat 112 ∧
      z.nat 113 = s.nat 113 ∧ z.nat 114 = s.nat 114 ∧ z.real 113 = s.real 113) := by
  apply Exec.weaken (A := 1+3+(1+(13+24*A.len)+24)) _ (by omega)
  apply Exec.seq (center_load p s)
  rintro r ⟨hc,hd,hr,hg',hf,hj,hi,hb⟩
  have hra : A.Read r.tick (r.tick.nat 117) := by
    rw [hr.tick.nat 117 (by omega)]
    exact ha.keep hr.tick (by omega)
  apply Exec.seq (run_netPass p r.tick hra ((hr.nat 4 (by omega)).trans h₀)
    ((hr.nat 3 (by omega)).trans h₁) (hg'.trans hg))
  rintro w ⟨h₁',h₂',hw⟩
  have hs := (hr.widen (l' := 100) (by omega) le_rfl).trans
    (hw.untick.widen le_rfl (by omega))
  apply (run_peak p w ((hs.nat 3 (by omega)).trans h₁)).post
  rintro z ⟨hz,hz'⟩
  have ht := (hw.untick.widen (h' := 106) le_rfl (by omega)).trans
    (hz'.widen (by omega) le_rfl)
  refine ⟨?_,hs.trans (hz'.widen (by omega) (by omega)),
    (ht.nat 111 (by omega)).trans hg',(ht.nat 112 (by omega)).trans hf,
    (ht.nat 113 (by omega)).trans hj,(ht.nat 114 (by omega)).trans hi,
    (ht.real 113 (by omega)).trans hb⟩
  rw [hz,hs.real 115 (by omega),hs.real 116 (by omega),
    hw.untick.real 114 (by omega),hd,h₁',h₂']
  simp only [State.tick,hf,hc]

end RAM

end OnlineMetricMatching.RunningTime
