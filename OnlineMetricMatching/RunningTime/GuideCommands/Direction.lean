module

public import OnlineMetricMatching.RunningTime.GuideCommands.LevelLoop

/-!
# Adding the signed stop to each direction

The two orientations use the same row loop with reversed input
registers. Add the positive part of the stop difference, saving each
result in a separate register before the final comparison.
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

def direction (a b d : ℕ) : Cmd :=
  .seq (levelLoop a b) <|
  .seq (.op (.sub 122 a b)) <|
  .seq (.op (.cast 123 4)) <|
  .seq (maxR 122 122 123) <|
  .op (.add d 120 122)

structure InputSite (s : State) (a k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ)
    (x : X) : Prop where
  rows : Rows s (s.nat a) k u σ N r x
  stop : s.real a = Z k u σ r x

variable {a b d : ℕ}

lemma InputSite.keep {s z : State} {l h : ℕ} (ha : InputSite s a k u σ N r x)
    (hf : Keeps s z l h) (hh : h < 256) (hi : h < a) : InputSite z a k u σ N r x := by
  refine ⟨?_,(hf.real a (.inr hi)).trans ha.stop⟩
  rw [hf.nat a (.inr hi)]
  exact ha.rows.keep hf hh

theorem run_direction (ports : Ports k t) (s : State) (hk : Space k X)
    (hc : Constants k s) (hn : s.nat 96 = L k + 1) (ha : 121 < a) (hb : 121 < b)
    (hd : 123 < d) (hx : InputSite s a k u σ N r x) (hy : InputSite s b k u σ N r y) :
    Exec ports (direction a b d) s (1 + loopTicks k + 8)
      (fun z ↦ z.real d = directed k u σ N r x y ∧ Constants k z ∧ Keeps s z 97 d) := by
  have hf₀ := (Keeps.refl s 1 1).tick
  apply Exec.seq (run_levelLoop ports s.tick hk hc.tick hn hb
    (a := a) (x := x) (y := y) (u := u) (σ := σ) (N := N) (r := r)
      (hx.rows.keep hf₀ (by omega)) (hy.rows.keep hf₀ (by omega)))
  rintro z ⟨hz,ht,hf⟩
  have he := (hf.real a (.inr ha)).trans hx.stop
  have hu := (hf.real b (.inr hb)).trans hy.stop
  unfold Exec
  simp [Cmd.run,Op.apply,run_maxR,State.putR,State.tick,Nat.add_assoc,ht.zero,he,hu,hz,
    directed,subtotal,Scales.levels,max_comm (Z k u σ r x - Z k u σ r y) 0]
  refine ⟨⟨ht.one,ht.zero,ht.len,?_⟩,(hf.untick.widen le_rfl (show 121 ≤ d by omega)).trans ?_⟩
  · simp [Function.update_of_ne (show 96 ≠ d by omega),ht.period]
  refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
  intro i hi
  simp only [Function.update_of_ne (show i ≠ d by omega),
    Function.update_of_ne (show i ≠ 122 by omega),Function.update_of_ne (show i ≠ 123 by omega)]

def pairLoad : Cmd :=
  .seq (.op (.copyN 130 98)) <|
  .seq (.op (.copyN 131 99)) <|
  .seq (.op (.copyR 130 98)) <|
  .seq (.op (.copyR 131 99)) <|
  .op (.copyR 132 97)

lemma run_pairLoad (ports : Ports k t) (s : State) (hx : InputSite s 98 k u σ N r x)
    (hy : InputSite s 99 k u σ N r y) (hd : s.real 97 = dist x y) :
    Exec ports pairLoad s.tick 9 (fun z ↦ InputSite z 130 k u σ N r x ∧
      InputSite z 131 k u σ N r y ∧ z.real 132 = dist x y ∧ Keeps s z 130 132) := by
  let z := ((((s.tick.tick.tick.tick.tick.tick.tick.tick.tick.tick.putN 130
    (s.nat 98)).putN 131 (s.nat 99)).putR 130 (s.real 98)).putR 131 (s.real 99)).putR 132
      (s.real 97)
  have hf : Keeps s z 130 132 := by
    refine ⟨?_,?_,rfl,rfl⟩
    all_goals
      intro i hi
      simp only [z,State.putR,State.putN,State.tick,
        Function.update_of_ne (show i ≠ 130 by omega),Function.update_of_ne (show i ≠ 131 by omega),
        Function.update_of_ne (show i ≠ 132 by omega)]
  refine ⟨z,?_,le_rfl,⟨?_,?_⟩,⟨?_,?_⟩,?_,hf⟩
  · simp [pairLoad,Cmd.run,Op.apply,State.tick,State.putR,State.putN,z]
  · have hn : z.nat 130 = s.nat 98 := by simp [z,State.putR,State.putN,State.tick]
    rw [hn]
    exact hx.rows.keep hf (by omega)
  · simpa [z,State.putN,State.putR,State.tick] using hx.stop
  · have hn : z.nat 131 = s.nat 99 := by simp [z,State.putR,State.putN,State.tick]
    rw [hn]
    exact hy.rows.keep hf (by omega)
  · simpa [z,State.putN,State.putR,State.tick] using hy.stop
  · simpa [z,State.putN,State.putR,State.tick] using hd

end RAM

end OnlineMetricMatching.RunningTime
