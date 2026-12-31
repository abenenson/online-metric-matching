module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerAddresses

/-!
# Memory used by the winning tables

The two banks receive different outputs. The only persistent writes
outside scratch are natural identifiers in slot 24 and real scores in
slot 27. In particular the uniform cache and geometry remain readable.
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

structure Inputs (ω : Tape t) (s : State) : Prop where
  ready : Ready k 29 40 ω s
  base : s.nat 31 = addr k 9 0
  copies : s.nat 81 = Fintype.card S
  rounded : s.nat 164 = 10 + bits k
  height : s.nat 165 = L k+1
  tables : Tables D N s

structure Frame (k : ℕ) (s w : State) : Prop where
  nat : ∀ i, (i < 96 ∨ 127 < i) → (i < addr k 33 0 ∨ addr k 34 0 ≤ i) → w.nat i = s.nat i
  real : ∀ i, (i < 96 ∨ 127 < i) → (i < addr k 36 0 ∨ addr k 37 0 ≤ i) → w.real i = s.real i
  draws : w.draws = s.draws
  remaining : w.remaining = s.remaining

def idOffset (i : S) (j : ℕ) := j*Fintype.card S + D.label i

lemma id_lt (i : S) (hj : j ≤ L k) : idOffset D i j < stride k :=
  (Geometry.packed_lt (Nat.lt_succ_of_le hj) (D.order i).isLt).trans_le
    ((Nat.mul_le_mul D.bounds.2 (D.size.trans (by have := D.bounds; omega))).trans
      (Geometry.dim_square k))

lemma frame_of_keeps {l h : ℕ} (a : Keeps s w l h) (hl : 96 ≤ l) (hh : h ≤ 127) :
    Frame k s w :=
  ⟨fun i hi _ ↦ a.nat i (by omega),fun i hi _ ↦ a.real i (by omega),a.draws,a.remaining⟩

lemma Frame.trans {v : State} (a : Frame k s w) (b : Frame k w v) : Frame k s v :=
  ⟨fun i hi he ↦ (b.nat i hi he).trans (a.nat i hi he),
    fun i hi he ↦ (b.real i hi he).trans (a.real i hi he),
    b.draws.trans a.draws,b.remaining.trans a.remaining⟩

variable {D N}

lemma Inputs.regs (h : Inputs D N ω s) : LayoutRegs k s := ⟨h.base,h.ready.stride⟩

lemma Inputs.keep (h : Inputs D N ω s) (f : Frame k s w) : Inputs D N ω w := by
  have lo (i) (hi : i < 96 ∨ i = 164 ∨ i = 165) : w.nat i = s.nat i :=
    f.nat i (by omega) (.inl (by have := Geometry.addr_large k 33 0; omega))
  have hi (i) (e : addr k 37 0 ≤ i) : w.nat i = s.nat i :=
    f.nat i (.inr (by have := Geometry.addr_large k 37 0; omega))
      (.inr (by unfold addr at *; omega))
  have hr := h.ready
  have ht := h.tables
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,f.draws.trans hr.draws,?_⟩,?_,?_,?_,?_,?_⟩
  · exact (lo 2 (by decide)).trans hr.size
  · exact (lo 3 (by decide)).trans hr.one
  · exact (lo 4 (by decide)).trans hr.zero
  · exact (lo 5 (by decide)).trans hr.base
  · exact (lo 6 (by decide)).trans hr.free
  · exact (lo 7 (by decide)).trans hr.len
  · exact (lo 8 (by decide)).trans hr.width
  · exact (lo 9 (by decide)).trans hr.stride
  · intro i he
    exact (f.real (256+i.val) (by omega) (.inl (by unfold addr; omega))).trans (hr.cache i he)
  · exact (lo 31 (by decide)).trans h.base
  · exact (lo 81 (by decide)).trans h.copies
  · exact (lo 164 (by decide)).trans h.rounded
  · exact (lo 165 (by decide)).trans h.height
  refine ⟨fun i ↦ (hi _ ?_).trans (ht.ranked i),
    fun x j hj ↦ (hi _ ?_).trans (ht.classIndex x j hj),
    fun x j hj ↦ (hi _ ?_).trans (ht.cutBit x j hj),
    fun x j hj ↦ (hi _ ?_).trans (ht.segment x j hj),
    fun x j hj ↦ (hi _ ?_).trans (ht.pointer x j hj),
    fun x j hj ↦ (hi _ ?_).trans (ht.palette x j hj),?_⟩
  all_goals try unfold addr; omega
  intro x j hj
  have hl := ht.list x j hj
  have hh := (read D N ht x hj).high
  refine ⟨(hi _ ?_).trans hl.count,(hi _ ?_).trans hl.key,
    fun y hy ↦ (hi _ ?_).trans (hl.color y hy),
    fun y hy ↦ (f.real _ (.inr ?_) (.inr ?_)).trans (hl.distance y hy),
    fun y hy ↦ (hi _ ?_).trans (hl.label y hy)⟩
  all_goals simp only [Input.header,Input.entry,addr] at *; omega

end Winners

end RAM

end OnlineMetricMatching.RunningTime
