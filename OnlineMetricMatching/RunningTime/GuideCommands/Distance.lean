module

public import OnlineMetricMatching.RunningTime.GuideCommands.Direction

/-!
# The guide distance command

The command consumes two pointer rows, their stop charges and the
normalized distance. It computes both directions and returns the exact
guide distance in cell 100 with a cubic instruction bound independent
of all ratios of distances.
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

def distance : Cmd :=
  .seq pairLoad <|
  .seq (direction 130 131 126) <|
  .seq (direction 131 130 125) <|
  .seq (maxR 100 126 125) (.op (.add 100 132 100))

def distanceTicks (k : ℕ) := 34 + 2 * loopTicks k

theorem distanceTicks_le (hk : 1 ≤ k) : distanceTicks k ≤ 10^6 * (k+1)^3 := by
  obtain ⟨hl,hh⟩ := DistanceWork.bounds hk
  have ha : 17 + levelTicks k ≤ 4000*(k+1)^2 := by
    unfold levelTicks
    nlinarith
  have hm := Nat.mul_le_mul hl ha
  unfold distanceTicks loopTicks
  nlinarith

theorem run_distance (ports : Ports k t) (s : State) (hk : Space k X) (hv : Valid k u σ N)
    (hc : Constants k s) (hn : s.nat 96 = L k + 1)
    (hx : InputSite s 98 k u σ N r x) (hy : InputSite s 99 k u σ N r y) (hd : s.real 97 = dist x y) :
    Exec ports distance s (distanceTicks k) (fun z ↦
      z.real 100 = guideDist k u σ N r x y ∧ Keeps s z 97 132) := by
  let b := 1 + loopTicks k + 8
  apply Exec.weaken (A := 1+9+(1+b+(1+b+4))) _ (by unfold distanceTicks b; omega)
  apply Exec.seq (run_pairLoad ports s hx hy hd)
  rintro z ⟨ha,hb,he,hf⟩
  have h₀ := (Keeps.refl z 1 1).tick
  apply Exec.seq (run_direction ports z.tick hk (hc.keep hf (by omega)).tick
    ((hf.nat 96 (by omega)).trans hn) (d := 126) (a := 130) (b := 131)
    (by omega) (by omega) (by omega)
    (ha.keep h₀ (by omega) (by omega)) (hb.keep h₀ (by omega) (by omega)))
  rintro w ⟨hw,hc',hw'⟩
  have ht := hw'.untick.tick
  apply Exec.seq (run_direction ports w.tick hk hc'.tick
    ((ht.nat 96 (by omega)).trans ((hf.nat 96 (by omega)).trans hn))
    (d := 125) (a := 131) (b := 130) (by omega) (by omega) (by omega)
    (hb.keep ht (by omega) (by omega)) (ha.keep ht (by omega) (by omega)))
  rintro d ⟨hu,_,hu'⟩
  have h₁ := (hu'.real 126 (by omega)).trans hw
  have h₂ := (hu'.real 132 (by omega)).trans ((ht.real 132 (by omega)).trans he)
  have hs := (hf.widen (l' := 97) (by omega) le_rfl).trans
    ((ht.widen le_rfl (by omega)).trans (hu'.widen le_rfl (by omega)))
  unfold Exec
  simp [Cmd.run,Op.apply,run_maxR,State.tick,State.putR,Nat.add_assoc,h₁,h₂,hu,
    ← exactGuideDist_eq hk hv r x y,exactGuideDist]
  exact hs.trans ⟨fun _ _ ↦ rfl,fun _ h ↦ Function.update_of_ne (by omega) _ _,rfl,rfl⟩

end RAM

end OnlineMetricMatching.RunningTime
