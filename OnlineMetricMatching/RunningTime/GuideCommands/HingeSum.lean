module

public import OnlineMetricMatching.RunningTime.GuideCommands.DrawCoin
public import OnlineMetricMatching.GuideCosts.HingeWeights

/-!
# Evaluating a guide's hinge coefficient

The loop visits precisely the finite range certified by the hinge
truncation bound. It doubles the scale after each contribution and
preserves both input cells, all natural cells and the cached tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Real
variable {k t : ℕ}

def hingeStep : Cmd :=
  .seq (.op (.div 103 101 96)) <|
  .seq (.op (.sub 103 97 103)) <|
  .seq (.branch (.realLE 103 102) (.op (.copyR 100 100)) (.op (.add 100 100 103))) <|
  .op (.add 101 101 101)

def hingeSum : Cmd :=
  .seq (.op (.cast 100 4)) <|
  .seq (.op (.cast 101 3)) <|
  .seq (.op (.cast 102 4)) <|
  .loop 97 hingeStep

def partialSum (k : ℕ) (x : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, max 0 (x - R i / m k)

def hingeState (s : State) (k : ℕ) (x : ℝ) (i : ℕ) (r : State) :=
  r.real 100 = partialSum k x i ∧ r.real 101 = R i ∧ r.real 102 = 0 ∧
  r.nat = s.nat ∧ r.draws = s.draws ∧ r.remaining = s.remaining ∧
    ∀ a, a < 100 ∨ 103 < a → r.real a = s.real a

theorem step_hinge (p : Ports k t) (s : State) (x : ℝ)
    (hm : s.real 96 = m k) (hx : s.real 97 = x) (i : ℕ) (r : State)
    (h : hingeState s k x i r) :
    Exec p hingeStep r.tick 8 (hingeState s k x (i+1)) := by
  rcases h with ⟨ha,hb,hc,hd,he,hf,hg⟩
  have h₁ := (hg 96 (by omega)).trans hm
  have h₂ := (hg 97 (by omega)).trans hx
  have hr : R (i+1) = R i + R i := by rw [R,R,pow_succ,mul_two]
  have ht : partialSum k x (i+1) = partialSum k x i + max 0 (x - R i / m k) :=
    sum_range_succ _ _
  unfold Exec
  simp [hingeStep,Cmd.run,Op.apply,State.tick,State.putR,Test.holds,h₁,h₂,
    ha,hb,hc,(m_pos k).ne',Nat.add_assoc]
  split <;> simp [hingeState,hd,he,hf,ht,hr] <;>
    simp_all [max_def]
  all_goals
    try refine ⟨by linarith,?_⟩
    intro a h
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact hg a h

theorem run_hingeSum (p : Ports k t) (s : State) (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0)
    (hn : s.nat 97 = hingeCount k) {x : ℝ} (hm : s.real 96 = m k) (hx : s.real 97 = x)
    (hu : x ≤ R (hingeCount k) / m k) :
    Exec p hingeSum s (7 + 9 * hingeCount k) (fun r ↦ r.real 100 = Phi k x ∧
      r.nat = s.nat ∧ r.draws = s.draws ∧ r.remaining = s.remaining ∧
      ∀ i, i < 100 ∨ 103 < i → r.real i = s.real i) := by
  let r := (((s.tick.tick.tick.tick.tick.tick.putR 100 0).putR 101 1).putR 102 0)
  have hi : hingeState s k x 0 r.tick := by
    simp [hingeState,partialSum,R,r,State.tick,State.putR]
    intro i h
    simp [Function.update_of_ne (show i ≠ 100 by omega),
      Function.update_of_ne (show i ≠ 101 by omega),
      Function.update_of_ne (show i ≠ 102 by omega)]
  obtain ⟨z,hz,ht,ha,_,_,hb,hc,hd,he⟩ :=
    Exec.loop_const (p := p) (s := r) (reg := 97) (hingeState s k x) 8 hn hi
      (fun i _ ↦ step_hinge p s x hm hx i)
  refine ⟨z,?_,?_,ha.trans (phi_truncate hu).symm,hb,hc,hd,he⟩
  · simpa only [hingeSum,Cmd.run,Op.apply,State.tick,Option.bind_some,
      State.putR,h₁,h₀,Nat.cast_one,Nat.cast_zero,r] using hz
  dsimp [r,State.putR,State.tick] at ht
  omega

end RAM

end OnlineMetricMatching.RunningTime
