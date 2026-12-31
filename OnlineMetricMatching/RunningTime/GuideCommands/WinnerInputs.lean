module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerFrame

/-!
# Lookup for one winning row

Copy labels index the identifiers. First-label ranks index the scores.
Compute both offsets and load the center header and palette size into
the input registers of the winning scan.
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

variable {D N} (p : Ports k t) {d a b c q : ℕ}

lemma fetch_spec (h : LayoutRegs k s) (hd : 96 ≤ d) (hh : d ≤ 125) (hr : r ≠ d)
    (hq : q ≤ 170) (hi : s.nat r ≤ stride k) :
    Exec p (fetch d r q) s (1000*stride k+2)
      (fun w ↦ w.nat d = s.nat (addr k (q+9) (s.nat r)) ∧ Keeps s w d d) := by
  unfold Exec
  rw [run_fetch p h (by omega) (by omega) hr q]
  refine ⟨_,rfl,?_,?_,?_,fun _ _ ↦ rfl,rfl,rfl⟩
  · simp only [advance,State.putN]
    have := slotTime_le hq hi
    omega
  · simp [advance,State.putN]
  intro i h'
  exact update_of_ne (by omega : i ≠ d) _ _

lemma packed_spec (s : State) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d)
    (hi : s.nat a ≤ stride k) (hj : s.nat a*s.nat b+s.nat c ≤ stride k) :
    Exec p (packed d a b c) s (10*stride k)
      (fun w ↦ w.nat d = s.nat a*s.nat b+s.nat c ∧ Keeps s w d d) := by
  unfold Exec
  rw [run_packed p s ha hb hc]
  refine ⟨_,rfl,?_,?_,?_,fun _ _ ↦ rfl,rfl,rfl⟩
  · exact Nat.add_le_add_left (packTime_le hi hj) _
  · simp [advance,State.putN]
  intro i h'
  exact update_of_ne (by omega : i ≠ d) _ _

def offsets := fetch 112 127 160 ;; packed 120 112 165 126 ;; packed 121 126 81 127
def offsetTicks (k : ℕ) := 1+(1000*stride k+2)+(1+10*stride k+10*stride k)

lemma offsets_spec (h : Inputs D N ω s) (i : S) (hj : j ≤ L k)
    (hl : s.nat 126 = j) (hi : s.nat 127 = D.label i) :
    Exec p offsets s (offsetTicks k) (fun w ↦
      w.nat 120 = D.row (D.v i) j ∧ w.nat 121 = idOffset D i j ∧ Keeps s w 112 121) := by
  have h₁ : s.nat 127 ≤ stride k := hi ▸ (D.order i).isLt.le.trans D.copies
  apply Exec.seq (fetch_spec p h.regs.tick (by decide : 96 ≤ 112) (by decide)
    (by decide : 127 ≠ 112) (by decide : 160 ≤ 170) h₁)
  rintro w ⟨hw,hf⟩
  have hw' : w.nat 112 = D.rank (D.v i) := by
    rw [hw]
    change s.nat (addr k 169 (s.nat 127)) = _
    rw [hi,h.tables.ranked]
  have hr : w.nat 112 * w.nat 165 + w.nat 126 = D.row (D.v i) j := by
    rw [hw',hf.untick.nat 165 (by decide),hf.untick.nat 126 (by decide),h.height,hl]
    rfl
  have h₂ : w.nat 112 ≤ stride k := hw' ▸ (D.rank_lt _).le.trans D.copies
  apply Exec.seq (packed_spec p w.tick (by decide : 112 ≠ 120) (by decide : 165 ≠ 120)
    (by decide : 126 ≠ 120) h₂ (hr.symm ▸ (D.row_small _ hj).le))
  rintro v ⟨hv,hg⟩
  have ha : Keeps s v 112 121 :=
    (hf.untick.widen le_rfl (by decide)).trans (hg.untick.widen (by decide) (by decide))
  have hv' : v.nat 126 = j := (ha.nat _ (by decide)).trans hl
  have hb : v.nat 126 * v.nat 81 + v.nat 127 = idOffset D i j := by
    rw [hv',ha.nat 81 (by decide),ha.nat 127 (by decide),h.copies,hi]
    rfl
  have h₃ : v.nat 126 ≤ stride k := hv' ▸ (by have := D.bounds; have := Geometry.dim_le k; omega)
  apply (packed_spec p v (by decide : 126 ≠ 121) (by decide : 81 ≠ 121)
    (by decide : 127 ≠ 121) h₃ (hb.symm ▸ (id_lt D i hj).le)).post
  rintro y ⟨hy,hk⟩
  exact ⟨(hk.nat _ (by decide)).trans (hv.trans hr),hy.trans hb,ha.trans (hk.widen (by decide) le_rfl)⟩

def header := fetch 97 120 164 ;; fetch 98 120 166 ;; op (.copyN 96 126)
def headerTicks (k : ℕ) := 1+(1000*stride k+2)+(1+(1000*stride k+2)+1)

lemma header_spec (h : Inputs D N ω s) (hj : j ≤ L k)
    (hl : s.nat 126 = j) (hi : s.nat 120 = D.row x j) :
    Exec p header s (headerTicks k) (fun w ↦
      w.nat 96 = j ∧ w.nat 97 = D.header x j ∧
      w.nat 98 = (D.net N x j).count ∧ Keeps s w 96 98) := by
  have ht : s.nat 120 ≤ stride k := hi.symm ▸ (D.row_small _ hj).le
  apply Exec.seq (fetch_spec p h.regs.tick (by decide : 96 ≤ 97) (by decide)
    (by decide : 120 ≠ 97) (by decide : 164 ≤ 170) ht)
  rintro w ⟨hw,hf⟩
  have hw' : w.nat 97 = D.header x j := by
    rw [hw]
    change s.nat (addr k 173 (s.nat 120)) = _
    rw [hi,h.tables.pointer _ _ hj]
  have hg := h.keep (frame_of_keeps hf.untick (by decide) (by decide))
  have he := hf.untick.nat 120 (by decide)
  apply Exec.seq (fetch_spec p hg.regs.tick (by decide : 96 ≤ 98) (by decide)
    (by decide : 120 ≠ 98) (by decide : 166 ≤ 170) (he.symm ▸ ht))
  rintro v ⟨hv,ha⟩
  have hv' : v.nat 98 = (D.net N x j).count := by
    rw [hv]
    change w.nat (addr k 175 (w.nat 120)) = _
    rw [he,hi,hg.tables.palette _ _ hj]
  have hb : Keeps s v 96 98 :=
    (hf.untick.widen (by decide) (by decide)).trans (ha.untick.widen (by decide) le_rfl)
  have hc : v.nat 97 = D.header x j := (ha.untick.nat _ (by decide)).trans hw'
  have hd : v.nat 126 = j := (hb.nat _ (by decide)).trans hl
  unfold Exec
  simp [Cmd.run,Op.apply,State.tick,State.putN,hc,hd,hv']
  apply hb.trans
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro i hi'
  exact update_of_ne (by omega : i ≠ 96) _ _

end Winners

end RAM

end OnlineMetricMatching.RunningTime
