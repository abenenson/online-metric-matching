module

public import OnlineMetricMatching.RunningTime.GuideCommands.Competition

/-!
# Loading weights and hinge corrections

A level record points to the site's center row in the natural bank
and holds its price weight in the real bank. The two hinge loops share
scratch space while preserving both weights and pointers.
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

def levelLoad : Cmd :=
  .seq (.op (.loadN 117 120)) <|
  .seq (.op (.loadN 109 121)) <|
  .seq (.op (.loadR 115 120)) <|
  .op (.loadR 116 121)

def hingeAt (i : ℕ) : Cmd := .seq (.op (.copyR 97 i)) hingeSum

def bothHinges : Cmd :=
  .seq (hingeAt 115) <|
  .seq (.op (.copyR 118 100)) (hingeAt 116)

structure Constants (k : ℕ) (s : State) : Prop where
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  len : s.nat 97 = hingeCount k
  period : s.real 96 = m k

lemma Constants.tick {s : State} (hc : Constants k s) : Constants k s.tick :=
  ⟨hc.one,hc.zero,hc.len,hc.period⟩

lemma Constants.keep {s z : State} {l h : ℕ} (hc : Constants k s) (hf : Keeps s z l h)
    (hl : 97 < l) : Constants k z :=
  ⟨(hf.nat 3 (by omega)).trans hc.one,(hf.nat 4 (by omega)).trans hc.zero,
    (hf.nat 97 (by omega)).trans hc.len,(hf.real 96 (by omega)).trans hc.period⟩

lemma run_levelLoad (p : Ports k t) (s : State) (hy : 256 ≤ s.nat 121) :
    Exec p levelLoad s.tick 7 (fun r ↦
      r.nat 117 = s.nat (s.nat 120) ∧ r.nat 109 = s.nat (s.nat 121) ∧
      r.real 115 = s.real (s.nat 120) ∧ r.real 116 = s.real (s.nat 121) ∧ Keeps s r 109 117) := by
  unfold Exec
  simp [levelLoad,Cmd.run,Op.apply,State.tick,State.putN,State.putR,Nat.add_assoc,
    Function.update_of_ne (show s.nat 121 ≠ 117 by omega),
    Function.update_of_ne (show s.nat 121 ≠ 115 by omega)]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 109 by omega),
      Function.update_of_ne (show a ≠ 115 by omega),
      Function.update_of_ne (show a ≠ 116 by omega),
      Function.update_of_ne (show a ≠ 117 by omega)]

lemma run_hingeAt (p : Ports k t) (s : State) (hc : Constants k s) (i : ℕ)
    (hu : s.real i ≤ R (hingeCount k) / m k) :
    Exec p (hingeAt i) s (9 + 9 * hingeCount k)
      (fun r ↦ r.real 100 = hinges k (s.real i) ∧ Constants k r ∧ Keeps s r 97 103) := by
  let z := s.tick.tick.putR 97 (s.real i)
  have hm : z.real 96 = m k := by simp [z,State.putR,State.tick,hc.period]
  have ht : z.real 97 = s.real i := by simp [z,State.putR]
  obtain ⟨r,hr,hb,ha,hn,hd,he,hf⟩ :=
    run_hingeSum p z hc.one hc.zero hc.len hm ht hu
  refine ⟨r,?_,?_,ha.trans (phi_truncate hu),?_,?_⟩
  · rw [hingeAt,Cmd.run,Cmd.run,Op.apply,Option.bind_some]
    exact hr
  · dsimp [z,State.tick,State.putR] at hb
    omega
  · exact ⟨by rw [hn]; exact hc.one,by rw [hn]; exact hc.zero,by rw [hn]; exact hc.len,
      (hf 96 (by omega)).trans hm⟩
  refine ⟨fun a _ ↦ congrFun hn a,?_,hd,he⟩
  intro a h
  exact (hf a (by omega)).trans (Function.update_of_ne (by omega) _ _)

lemma run_bothHinges (p : Ports k t) (s : State) (hc : Constants k s)
    (hx : s.real 115 ≤ R (hingeCount k) / m k) (hy : s.real 116 ≤ R (hingeCount k) / m k) :
    Exec p bothHinges s (21 + 18 * hingeCount k) (fun z ↦
      z.real 118 = hinges k (s.real 115) ∧ z.real 100 = hinges k (s.real 116) ∧
      Constants k z ∧ Keeps s z 97 118 ∧
      (∀ i, 103 < i → i < 118 → z.real i = s.real i ∧ z.nat i = s.nat i)) := by
  apply Exec.weaken (A := 1+(9+9*hingeCount k)+(1+1+(9+9*hingeCount k))) _ (by omega)
  apply Exec.seq (run_hingeAt p s.tick hc.tick 115 hx)
  rintro r ⟨hr,hc',hf⟩
  let w := r.tick.tick.putR 118 (r.real 100)
  have hw : Keeps r w 118 118 := by
    exact ⟨fun _ _ ↦ rfl,fun i h ↦ Function.update_of_ne (by omega) _ _,rfl,rfl⟩
  have he : w.real 116 = s.real 116 := (hw.real 116 (by omega)).trans (hf.real 116 (by omega))
  have hu := run_hingeAt p w (hc'.keep hw (by omega)) 116 (he.le.trans hy)
  apply Exec.seq (I := fun u ↦ u = w) (Exec.op rfl rfl rfl)
  rintro _ rfl
  apply hu.post
  rintro z ⟨hz,ht,hz'⟩
  refine ⟨?_,hz.trans (congrArg _ he),ht,?_,?_⟩
  · rw [hz'.real 118 (by omega)]
    simpa [w,State.putR,State.tick] using hr
  · exact ((hf.untick.widen le_rfl (by omega)).trans
      (hw.widen (by omega) le_rfl)).trans (hz'.widen le_rfl (by omega))
  intro i hi hj
  exact ⟨(hz'.real i (by omega)).trans ((hw.real i (by omega)).trans (hf.real i (by omega))),
    (hz'.nat i (by omega)).trans ((hw.nat i (by omega)).trans (hf.nat i (by omega)))⟩

end RAM

end OnlineMetricMatching.RunningTime
