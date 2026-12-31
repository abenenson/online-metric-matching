module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerScan

/-!
# Writing both entries of a winning row

An identifier is written for each copy. A score can be written
several times when copies coincide. The exact two updates below make
the effect of each write explicit and advance the copy counter.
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

structure Writes (s w : State) (a b id : ℕ) (score : ℝ) : Prop where
  level : w.nat 126 = s.nat 126
  next : w.nat 127 = s.nat 127 + 1
  nat : ∀ i, i < 96 ∨ 127 < i → w.nat i = update s.nat a id i
  real : ∀ i, i < 96 ∨ 127 < i → w.real i = update s.real b score i
  draws : w.draws = s.draws
  remaining : w.remaining = s.remaining

variable {D N} {a b id : ℕ} {value : ℝ} (p : Ports k t)

lemma Writes.pre {v : State} (h : Writes v w a b id value) (hf : Keeps s v 96 125) :
    Writes s w a b id value := by
  refine ⟨h.level.trans (hf.nat _ (by decide)),h.next.trans (congrArg (·+1) (hf.nat _ (by decide))),
    ?_,?_,h.draws.trans hf.draws,h.remaining.trans hf.remaining⟩
  · intro i hi
    rw [h.nat i hi,update_apply,update_apply,hf.nat i (by omega)]
  intro i hi
  rw [h.real i hi,update_apply,update_apply,hf.real i (by omega)]

lemma Writes.frame (h : Writes s w (addr k 33 a) (addr k 36 b) id value)
    (ha : a < stride k) (hb : b < stride k) : Frame k s w := by
  refine ⟨?_,?_,h.draws,h.remaining⟩
  · intro i hi he
    rw [h.nat i hi,update_of_ne (by unfold addr at *; omega : i ≠ addr k 33 a)]
  intro i hi he
  rw [h.real i hi,update_of_ne (by unfold addr at *; omega : i ≠ addr k 36 b)]

def storeBoth := op (.storeR 123 100) ;; op (.storeN 122 118) ;; op (.succ 127 127)

lemma storeBoth_spec (s : State) (hi : 256 ≤ s.nat 122) :
    Exec p storeBoth s 5 (fun w ↦ Writes s w (s.nat 122) (s.nat 123) (s.nat 118) (s.real 100)) := by
  unfold Exec storeBoth
  simp [Cmd.run,State.tick,Op.apply,State.putR,State.putN,Nat.add_assoc]
  refine ⟨?_,?_,?_,fun _ _ ↦ rfl,rfl,rfl⟩
  · simp (disch := omega) only [update_of_ne]
  · simp (disch := omega) only [update_self,update_of_ne]
  intro i hi'
  exact update_of_ne (by omega : i ≠ 127) _ _

def output := slot 122 121 24 ;; slot 123 120 27 ;; storeBoth
def outputTicks (k : ℕ) := 1+1000*stride k+(1+1000*stride k+5)

lemma slot_spec {d q : ℕ} (h : LayoutRegs k s) (hd : 9 ≠ d) (hr : r ≠ d)
    (hq : q ≤ 170) (hi : s.nat r ≤ stride k) :
    Exec p (slot d r q) s (1000*stride k)
      (fun w ↦ w.nat d = addr k (q+9) (s.nat r) ∧ Keeps s w d d) := by
  unfold Exec
  rw [run_slot p h hd hr]
  refine ⟨_,rfl,Nat.add_le_add_left (slotTime_le hq hi) _,?_,?_,fun _ _ ↦ rfl,rfl,rfl⟩
  · simp [advance,State.putN]
  intro i hi'
  exact update_of_ne (by omega : i ≠ d) _ _

lemma output_spec (h : LayoutRegs k s) (ha : s.nat 121 < stride k) (hb : s.nat 120 < stride k) :
    Exec p output s (outputTicks k) (fun w ↦
      Writes s w (addr k 33 (s.nat 121)) (addr k 36 (s.nat 120)) (s.nat 118) (s.real 100)) := by
  apply Exec.seq (slot_spec p h.tick (by decide : 9 ≠ 122) (by decide : 121 ≠ 122)
    (by decide : 24 ≤ 170) ha.le)
  rintro v ⟨hv,hf⟩
  have hv' : LayoutRegs k v :=
    ⟨(hf.untick.nat _ (by decide)).trans h.base,(hf.untick.nat _ (by decide)).trans h.step⟩
  have hi := hf.untick.nat 120 (by decide)
  apply Exec.seq (slot_spec p hv'.tick (by decide : 9 ≠ 123) (by decide : 120 ≠ 123)
    (by decide : 27 ≤ 170) (hi.symm ▸ hb.le))
  rintro w ⟨hw,hg⟩
  have hk : Keeps s w 96 125 :=
    (hf.untick.widen (by decide) (by decide)).trans (hg.untick.widen (by decide) (by decide))
  have ha' : w.nat 122 = addr k 33 (s.nat 121) := (hg.untick.nat _ (by decide)).trans hv
  have hb' : w.nat 123 = addr k 36 (s.nat 120) := hw.trans (congrArg _ hi)
  apply (storeBoth_spec p w (ha'.symm ▸ Geometry.addr_large ..)).post
  intro y hy
  have he : Keeps s w 122 123 :=
    (hf.untick.widen le_rfl (by decide)).trans (hg.untick.widen (by decide) le_rfl)
  rw [ha',hb',he.nat 118 (by decide),he.real 100 (by decide)] at hy
  exact hy.pre hk

def step := evaluate ;; output
def stepTicks (k : ℕ) := 1+evalTicks k+outputTicks k

variable (hv : Valid k D.u D.σ N) (hp : ∀ g : Groups k, count N g ≤ k)
    (e : Coord k N (Private k) ↪ Fin t) (he : ∀ d, (e d).val = Layout.guideIndex d)

include hv hp he in
lemma step_spec (h : Inputs D N ω s) (i : S) (hj : j ≤ L k)
    (hl : s.nat 126 = j) (hi : s.nat 127 = D.label i) :
    Exec p step s (stepTicks k) (fun w ↦
      let u := colors (drawBlock e rates ω)
      Writes s w (addr k 33 (idOffset D i j)) (addr k 36 (D.row (D.v i) j))
        (winnerID k D.u D.σ (center D N u) D.onto D.order j (D.v i))
        (F k D.u D.σ N u j (D.v i))) := by
  apply Exec.seq (evaluate_spec p hv hp e he h.tick i hj hl hi)
  rintro w ⟨hr,ha,hb,hc,hf⟩
  have hw := h.keep (frame_of_keeps hf.untick le_rfl (by decide))
  apply (output_spec p hw.regs (ha.symm ▸ id_lt D i hj) (hr.symm ▸ D.row_small _ hj)).post
  intro y hy
  rw [ha,hr,hb,hc] at hy
  exact hy.pre (hf.untick.widen le_rfl (by decide))

end Winners

end RAM

end OnlineMetricMatching.RunningTime
