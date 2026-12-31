module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerProgress

/-!
# Loops over levels and copy labels

At every level the inner loop visits the labels in local order and
resets its own counter. The outer loop visits all levels including
the last. The iteration charges are bounded using the component size.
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
namespace Winners
open Geometry (Input Tables addr stride)
open TreeCommands (Chosen winnerID)
variable {S : Type} [Fintype S] (D : Input k X S) (N : Nets X) (z : Colors)
  {s w : State} {ω : Tape t}
open Cmd
local infixr:60 " ;; " => Cmd.seq

def level := op (.zero 127) ;; loop 81 step ;; op (.succ 126 126)
def levelTicks (k : ℕ) := 1+1+(1+(1+k+k*stepTicks k)+1)
def fill := op (.zero 126) ;; loop 165 level
def fillTicks (k : ℕ) := 1+1+(1+(L k+1)+(L k+1)*levelTicks k)

variable {D N z} {n : ℕ} (p : Ports k t)

lemma reset_spec (d : ℕ) (s : State) :
    Exec p (op (.zero d)) s 1 (fun w ↦ w.nat d = 0 ∧ Keeps s w d d) := by
  unfold Exec
  simp [Cmd.run,Op.apply,State.tick,State.putN]
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro i hi
  exact update_of_ne (by omega : i ≠ d) _ _

lemma advance_spec (s : State) :
    Exec p (op (.succ 126 126)) s 1 (fun w ↦ w.nat 126 = s.nat 126 + 1 ∧ Keeps s w 96 127) := by
  unfold Exec
  simp [Cmd.run,Op.apply,State.tick,State.putN]
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro i hi
  exact update_of_ne (by omega : i ≠ 126) _ _

variable (hv : Valid k D.u D.σ N) (hp : ∀ g : Groups k, count N g ≤ k)
    (e : Coord k N (Private k) ↪ Fin t) (he : ∀ d, (e d).val = Layout.guideIndex d)

include hv hp he in
lemma level_spec (h : Inputs D N ω s) (hj : j < L k+1)
    (hw : Progress D N (colors (drawBlock e rates ω)) s j 0 w) :
    Exec p level w.tick (levelTicks k)
      (Progress D N (colors (drawBlock e rates ω)) s (j+1) 0) := by
  let u := colors (drawBlock e rates ω)
  apply Exec.seq (reset_spec p 127 w.tick.tick)
  rintro v ⟨hv',hf⟩
  have hg := hf.untick.untick.widen (by decide : 96 ≤ 127) le_rfl
  have ht := hw.frame.trans (frame_of_keeps hg le_rfl le_rfl)
  have hu := (h.keep ht).copies
  have h₀ : Copies D N u s j 0 v.tick.tick :=
    ⟨⟨hw.frame.trans (frame_of_keeps hg.tick.tick le_rfl le_rfl),
      (hf.untick.untick.nat _ (by decide)).trans hw.level,hw.filled.keep hg.tick.tick⟩,hv'⟩
  have hb := Exec.loop_const (Copies D N u s j) (stepTicks k) (s := v.tick) (p := p)
    (reg := 81) (n := Fintype.card S) (c := step) hu h₀
    (fun _ hn _ hw' ↦ copies_step p hv hp e he h (by omega) hn hw')
  apply Exec.seq (hb.weaken (show 1+Fintype.card S+Fintype.card S*stepTicks k ≤
    1+k+k*stepTicks k from Nat.add_le_add (Nat.add_le_add_left D.size _) (Nat.mul_le_mul_right _ D.size)))
  rintro y ⟨hy,_⟩
  apply (advance_spec p y).post
  rintro a ⟨ha,hk⟩
  exact ⟨hy.frame.trans (frame_of_keeps hk le_rfl le_rfl),
    ha.trans (congrArg (·+1) hy.level),hy.filled.next.keep hk⟩

include hv hp he in
lemma fill_spec (h : Inputs D N ω s) :
    Exec p fill s (fillTicks k)
      (Progress D N (colors (drawBlock e rates ω)) s (L k+1) 0) := by
  let u := colors (drawBlock e rates ω)
  apply Exec.seq (reset_spec p 126 s.tick)
  rintro v ⟨hv',hf⟩
  have ht := frame_of_keeps hf.untick (by decide) (by decide) (k := k)
  apply Exec.loop_const (fun j ↦ Progress D N u s j 0) (levelTicks k) (h.keep ht).height
  · exact ⟨frame_of_keeps hf.untick.tick (by decide) (by decide),hv',fun _ _ _ he' ↦ by omega⟩
  exact fun _ hj _ hw' ↦ level_spec p hv hp e he h hj hw'

lemma stepTicks_le (k : ℕ) : stepTicks k ≤ 10^13*stride k := by
  have hh : (k+1)^3 ≤ stride k := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 0 < stride k := by unfold stride; positivity
  have hw := winningTicks_le k
  unfold stepTicks evalTicks offsetTicks scanTicks headerTicks outputTicks
  omega

lemma fillTicks_le (hk : 1 ≤ k) : fillTicks k ≤ 10^18*(k+1)^42 := by
  have hm : L k+1 ≤ 256*(k+1) := (Layout.dimensions hk).1.le
  have hs := stepTicks_le k
  have ht : 1 ≤ stride k := by unfold stride; exact one_le_pow₀ (by omega)
  have hl : levelTicks k ≤ 10^14 * (k+1) * stride k := by
    unfold levelTicks
    have h₁ := Nat.mul_le_mul_left k ht
    have h₂ := Nat.mul_le_mul_left k hs
    rw [Nat.mul_left_comm] at h₂
    rw [Nat.mul_assoc,Nat.succ_mul]
    omega
  have hq : (k+1) ≤ (k+1)*((k+1)*stride k) := Nat.le_mul_of_pos_right _ (by positivity)
  have h₃ := Nat.mul_le_mul hm hl
  rw [show 256*(k+1)*(10^14*(k+1)*stride k) =
      (256*10^14)*((k+1)*((k+1)*stride k)) by ring] at h₃
  unfold fillTicks
  rw [show (k+1)^42 = (k+1)*((k+1)*stride k) by unfold stride; ring]
  omega

end Winners

end RAM

end OnlineMetricMatching.RunningTime
