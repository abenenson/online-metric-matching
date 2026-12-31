module

public import OnlineMetricMatching.RunningTime.GuideCommands.LevelValue

/-!
# Accumulating the weighted level sum

Two cursors traverse the guide's records in parallel. The accumulator
holds the sum over the visited prefix and the scale starts at one,
doubling once for each split.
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

def Rows (s : State) (base k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ) (x : X) :=
  ∀ j < L k + 1, AtLevel s (base+j) k u σ N r j x

lemma Rows.keep {s z : State} {a l h : ℕ} (hA : Rows s a k u σ N r x)
    (hf : Keeps s z l h) (hh : h < 256) : Rows z a k u σ N r x :=
  fun j hj ↦ (hA j hj).keep hf hh

def subtotal (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ) (x y : X) (i : ℕ) :=
  ∑ j ∈ range i, R j * (competition k u σ N r j x y + max 0 (correction k u σ r x y j))

def levelStep : Cmd :=
  .seq levelValue <|
  .seq (.op (.cast 119 4)) <|
  .seq (maxR 119 119 118) <|
  .seq (.op (.add 119 113 119)) <|
  .seq (.op (.mul 119 121 119)) <|
  .seq (.op (.add 120 120 119)) <|
  .seq (.op (.add 121 121 121)) <|
  .seq (.op (.succ 120 120)) <|
  .op (.succ 121 121)

def levelInit (a b : ℕ) : Cmd :=
  .seq (.op (.copyN 120 a)) <|
  .seq (.op (.copyN 121 b)) <|
  .seq (.op (.cast 120 4)) <|
  .op (.cast 121 3)

def levelLoop (a b : ℕ) := Cmd.seq (levelInit a b) (.loop 96 levelStep)

def levelInv (s : State) (a b k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X)
    (r : ℕ) (x y : X) (i : ℕ) (z : State) :=
  z.nat 120 = s.nat a + i ∧ z.nat 121 = s.nat b + i ∧
  z.real 120 = subtotal k u σ N r x y i ∧ z.real 121 = R i ∧
  Constants k z ∧ Keeps s z 97 121

variable {a b : ℕ}

lemma start_levels (ports : Ports k t) (s : State) (hc : Constants k s) (hb : 121 < b) :
    Exec ports (levelInit a b) s.tick 7
      (fun z ↦ z.nat 96 = s.nat 96 ∧ levelInv s a b k u σ N r x y 0 z.tick) := by
  unfold Exec
  simp [levelInit,Cmd.run,Op.apply,State.tick,State.putR,State.putN,levelInv,
    Function.update_of_ne (show b ≠ 120 by omega),subtotal,hc.one,hc.zero,R,Nat.add_assoc]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,rfl,rfl⟩⟩
  · simp [hc.one]
  · simp [hc.zero]
  · simp [hc.len]
  · simp [hc.period]
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 120 by omega),
      Function.update_of_ne (show a ≠ 121 by omega)]

lemma step_levels (ports : Ports k t) (s : State) (hk : Space k X)
    (hx : Rows s (s.nat a) k u σ N r x) (hy : Rows s (s.nat b) k u σ N r y)
    (i : ℕ) (hi : i < L k+1) (w : State) (hw : levelInv s a b k u σ N r x y i w) :
    Exec ports levelStep w.tick (17 + levelTicks k) (levelInv s a b k u σ N r x y (i+1)) := by
  rcases hw with ⟨ha,hb,ht,hr,hc,hf⟩
  have hl := (hx i hi).keep hf.tick.tick (by omega)
  have hm := (hy i hi).keep hf.tick.tick (by omega)
  rw [← ha] at hl
  rw [← hb] at hm
  apply Exec.weaken (A := 1+levelTicks k+16) _ (by omega)
  apply Exec.seq (run_levelValue ports _ hk hc.tick.tick hl hm)
  rintro z ⟨he,hd,hz,hg⟩
  have h₁ := (hg.untick.untick.nat 120 (by omega)).trans ha
  have h₂ := (hg.untick.untick.nat 121 (by omega)).trans hb
  have h₃ := (hg.untick.untick.real 120 (by omega)).trans ht
  have h₄ := (hg.untick.untick.real 121 (by omega)).trans hr
  have hs : R (i+1) = R i + R i := by rw [R,R,pow_succ,mul_two]
  have hu : subtotal k u σ N r x y (i+1) = subtotal k u σ N r x y i +
      R i * (competition k u σ N r i x y + max 0 (correction k u σ r x y i)) := sum_range_succ _ _
  unfold Exec
  simp [Cmd.run,Op.apply,run_maxR,State.tick,State.putN,State.putR,levelInv,
    hz.zero,he,hd,h₁,h₂,h₃,h₄,hs,hu,Nat.add_assoc]
  refine ⟨⟨?_,?_,?_,?_⟩,(hf.trans (hg.untick.untick.widen le_rfl (by omega))).trans ?_⟩
  · simp [hz.one]
  · simp [hz.zero]
  · simp [hz.len]
  · simp [hz.period]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro a ha
    simp only [Function.update_of_ne (show a ≠ 119 by omega),
      Function.update_of_ne (show a ≠ 120 by omega),
      Function.update_of_ne (show a ≠ 121 by omega)]

def loopTicks (k : ℕ) := 9 + (L k+1) + (L k+1)*(17+levelTicks k)

theorem run_levelLoop (ports : Ports k t) (s : State) (hk : Space k X)
    (hc : Constants k s) (hn : s.nat 96 = L k + 1) (hb : 121 < b)
    (hx : Rows s (s.nat a) k u σ N r x) (hy : Rows s (s.nat b) k u σ N r y) :
    Exec ports (levelLoop a b) s (loopTicks k)
      (fun z ↦ z.real 120 = subtotal k u σ N r x y (L k+1) ∧ Constants k z ∧ Keeps s z 97 121) := by
  apply Exec.weaken (A := 1+7+(1+(L k+1)+(L k+1)*(17+levelTicks k))) _ (by unfold loopTicks; omega)
  apply Exec.seq (start_levels (a := a) (x := x) (y := y) (N := N) (r := r) (u := u)
    (σ := σ) ports s hc hb)
  rintro z ⟨he,hi⟩
  exact (Exec.loop_const _ _ (he.trans hn) hi (step_levels ports s hk hx hy)).post
    fun _ h ↦ ⟨h.2.2.1,h.2.2.2.2⟩

end RAM

end OnlineMetricMatching.RunningTime
