module

public import OnlineMetricMatching.RunningTime.GuideCommands.Center

/-!
# Maximizing the center offers

The second row supplies possible subtracting centers. The inner pass
runs once per such center and inspects only the first row. The accumulator
therefore visits the Cartesian product of the two center lists.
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

def outerStart : Cmd :=
  .seq (.op (.succ 111 117)) <|
  .seq (.op (.loadN 111 111)) <|
  .seq (.op (.succ 113 109)) <|
  .seq (.op (.loadN 112 113)) <|
  .seq (.op (.succ 113 113)) <|
  .seq (.op (.zero 114)) <|
  .seq (.op (.loadN 115 109)) <|
  .op (.cast 113 4)

def outerStep : Cmd :=
  .seq centerStep <|
  .seq (firstMax 114 113 106) <|
  .seq (.op (.succ 113 113)) <|
  .op (.succ 114 114)

def centerMax : Cmd := .seq outerStart (.loop 115 outerStep)

def outerInv (A B : Row) (s : State) (i : ℕ) (r : State) :=
  r.nat 111 = A.tag ∧ r.nat 112 = B.tag ∧ r.nat 113 = s.nat 109+2+i ∧ r.nat 114 = i ∧
  r.real 113 = foldMax (A.offer B (s.real 115) (s.real 116)) i ∧
  r.nat 117 = s.nat 117 ∧ Keeps s r 100 114

variable {A B : Row}

lemma start_outer (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (hb : B.Read s (s.nat 109)) (h₀ : s.nat 4 = 0) :
    Exec p outerStart s.tick 15 (fun r ↦ r.nat 115 = B.len ∧
      outerInv A B (s.putN 115 B.len) 0 r.tick) := by
  have h1 := ha.high
  have h2 := hb.high
  unfold Exec
  simp [outerStart,Cmd.run,Op.apply,State.tick,State.putR,State.putN,outerInv,foldMax,
    Function.update_of_ne (show s.nat 117+1 ≠ 111 by omega),
    Function.update_of_ne (show s.nat 109+1 ≠ 111 by omega),
    Function.update_of_ne (show s.nat 109+1 ≠ 113 by omega),
    Function.update_of_ne (show s.nat 109 ≠ 111 by omega),
    Function.update_of_ne (show s.nat 109 ≠ 112 by omega),
    Function.update_of_ne (show s.nat 109 ≠ 113 by omega),
    Function.update_of_ne (show s.nat 109 ≠ 114 by omega),
    h₀,ha.tag,hb.tag,hb.len,Nat.add_assoc]
  refine ⟨?_,?_,rfl,rfl⟩
  · intro a ha
    by_cases h : a = 115
    · simp [h]
    simp only [Function.update_of_ne h,Function.update_of_ne (show a ≠ 111 by omega),
      Function.update_of_ne (show a ≠ 112 by omega),Function.update_of_ne (show a ≠ 113 by omega),
      Function.update_of_ne (show a ≠ 114 by omega)]
  intro a ha
  exact Function.update_of_ne (by omega) _ _

lemma step_outer (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (hb : B.Read s (s.nat 109)) (h₀ : s.nat 4 = 0) (h₁ : s.nat 3 = 1)
    (i : ℕ) (hi : i < B.len) (r : State) (hr : outerInv A B s i r) :
    Exec p outerStep r.tick (50 + 24*A.len) (outerInv A B s (i+1)) := by
  rcases hr with ⟨hg,ht,hc,hn,hl,hm,hf⟩
  have hra : A.Read r.tick.tick (r.tick.tick.nat 117) := by
    change A.Read r.tick.tick (r.nat 117)
    rw [hm]
    exact ha.keep hf.tick.tick (by omega)
  apply Exec.weaken (A := 1+(42+24*A.len)+7) _ (by omega)
  apply Exec.seq (run_center p r.tick.tick hra ((hf.nat 4 (by omega)).trans h₀)
    ((hf.nat 3 (by omega)).trans h₁) hg)
  rintro z ⟨hpeak,hz,hg',ht',hc',hn',hl'⟩
  have he := hf.trans hz.untick.untick
  have hv : z.real 106 = A.offer B (s.real 115) (s.real 116) i := by
    have hd := hb.keep hf (by omega)
    simp only [hpeak,Row.offer,State.tick,hf.real 115 (by omega),hf.real 116 (by omega),
      ht,hc,hd.gap i hi,hd.color i hi]
  have hu : z.nat 117 = s.nat 117 := (hz.nat 117 (by omega)).trans hm
  unfold Exec
  simp [Cmd.run,Op.apply,run_firstMax,State.tick,State.putN,State.putR,outerInv,
    hg',ht',hc',hn',hl',hg,ht,hc,hn,hl,hu,hv,he.nat 4 (by omega),h₀,foldMax_step]
  refine ⟨rfl,he.trans ?_⟩
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 113 by omega),
      Function.update_of_ne (show a ≠ 114 by omega)]

theorem run_centerMax (p : Ports k t) (s : State) (ha : A.Read s (s.nat 117))
    (hb : B.Read s (s.nat 109)) (h₀ : s.nat 4 = 0) (h₁ : s.nat 3 = 1) :
    Exec p centerMax s (17 + B.len + B.len*(50+24*A.len))
      (fun z ↦ z.real 113 = foldMax (A.offer B (s.real 115) (s.real 116)) B.len ∧
        Keeps s z 100 115) := by
  apply Exec.weaken (A := 1+15+(1+B.len+B.len*(50+24*A.len))) _ (by omega)
  apply Exec.seq (start_outer p s ha hb h₀)
  rintro r ⟨hn,hi⟩
  have hf : Keeps s (s.putN 115 B.len) 115 115 :=
    ⟨fun i h ↦ Function.update_of_ne (by omega) _ _,fun _ _ ↦ rfl,rfl,rfl⟩
  have hd := ha.keep hf (by omega)
  have he := hb.keep hf (by omega)
  rw [← hf.nat 117 (by omega)] at hd
  rw [← hf.nat 109 (by omega)] at he
  apply (Exec.loop_const _ _ hn hi (step_outer p _ hd he
    ((hf.nat 4 (by omega)).trans h₀) ((hf.nat 3 (by omega)).trans h₁))).post
  rintro z ⟨_,_,_,_,hl,_,hz⟩
  exact ⟨hl,(hf.widen (by omega) le_rfl).trans (hz.widen le_rfl (by omega))⟩

end RAM

end OnlineMetricMatching.RunningTime
