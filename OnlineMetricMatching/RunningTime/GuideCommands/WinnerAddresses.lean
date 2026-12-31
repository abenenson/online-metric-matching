module

public import OnlineMetricMatching.RunningTime.GuideCommands.OrderedCenters

/-!
# Address arithmetic for winning rows

A slot number is fixed in the program. Add one stride for each slot,
then use a variable offset. Each address computation writes only its
destination, and the time charge includes the individual increments.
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

def slot (d r : ℕ) : ℕ → Cmd
  | 0 => add d 31 r
  | q+1 => slot d r q ;; incBy d 9

def slotTime (k q i : ℕ) := 3+2*i+q*(2+2*stride k)

structure LayoutRegs (k : ℕ) (s : State) : Prop where
  base : s.nat 31 = addr k 9 0
  step : s.nat 9 = stride k

variable (p : Ports k t) {d a b c : ℕ}

lemma LayoutRegs.tick (h : LayoutRegs k s) : LayoutRegs k s.tick := ⟨h.base,h.step⟩

lemma run_slot (h : LayoutRegs k s) (hd : 9 ≠ d) (hr : r ≠ d) (q : ℕ) :
    (slot d r q).run p s =
    some (advance (s.putN d (addr k (q+9) (s.nat r))) (slotTime k q (s.nat r))) := by
  induction q generalizing s with
  | zero => rw [slot,run_add _ _ _ _ _ hr,h.base]; simp [slotTime,addr]
  | succ q ih =>
    rw [slot,Cmd.run,ih h.tick,Option.bind_some,run_incBy]
    simp [State.tick,advance,State.putN,hd,h.step,slotTime,addr,Nat.succ_mul]
    ring_nf
    trivial

def fetch (d r q : ℕ) := slot d r q ;; op (.loadN d d)

lemma run_fetch (h : LayoutRegs k s) (hd : d < 256) (hl : 9 ≠ d) (hr : r ≠ d) (q : ℕ) :
    (fetch d r q).run p s =
    some (advance (s.putN d (s.nat (addr k (q+9) (s.nat r)))) (slotTime k q (s.nat r)+2)) := by
  rw [fetch,Cmd.run,run_slot p h.tick hl hr,Option.bind_some,Cmd.run,Op.apply]
  have he := (hd.trans_le (Geometry.addr_large k (q+9) (s.nat r))).ne'
  simp [advance,State.tick,State.putN,he]
  omega

def packed (d a b c : ℕ) := mul d a b ;; incBy d c
def packTime (i n j : ℕ) := 5 + i*(2+2*n) + 2*j

lemma run_packed (s : State) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    (packed d a b c).run p s =
    some (advance (s.putN d (s.nat a * s.nat b + s.nat c))
      (packTime (s.nat a) (s.nat b) (s.nat c))) := by
  rw [packed,Cmd.run,run_mul p _ _ _ _ ha hb,Option.bind_some,run_incBy]
  simp [advance,State.tick,State.putN,hc,packTime]
  omega

lemma slotTime_le {i q : ℕ} (hq : q ≤ 170) (hi : i ≤ stride k) :
    slotTime k q i ≤ 1000*stride k := by
  have := Nat.mul_le_mul_right (2+2*stride k) hq
  have : 0 < stride k := by unfold stride; positivity
  unfold slotTime
  omega

lemma packTime_le {i n j : ℕ} (hi : i ≤ stride k) (hj : i*n+j ≤ stride k) :
    packTime i n j ≤ 10*stride k := by
  have : 0 < stride k := by unfold stride; positivity
  have h : packTime i n j = 5 + 2*i + 2*(i*n+j) := by unfold packTime; ring
  omega

end Winners

end RAM

end OnlineMetricMatching.RunningTime
