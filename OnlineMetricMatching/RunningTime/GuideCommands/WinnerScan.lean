module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerInputs

/-!
# Scanning a geometry row on the common tape

Read the header and run the lexicographic scan with the rectangular
cache. Save the header address for the following label lookup. All facts
in this scan apply also on the null set of tapes with tied scores.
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

variable {D N}

def scanRow := header ;; op (.copyN 114 97) ;; winningCenter
def scanTicks (k : ℕ) := 1+headerTicks k+(1+1+winningTicks k)

structure Selected (D : Input k X S) (N : Nets X) (z : Colors) (x : X) (j : ℕ) (w : State) :
    Prop where
  pointer : w.nat 114 = D.header x j
  score : w.real 100 = F k D.u D.σ N z j x
  win : rankedWinner k D.u D.σ N z j x (listed D N x j) (row D N x j).len (w.nat 100)

lemma savePointer (p : Ports k t) (s : State) :
    Exec p (op (.copyN 114 97)) s 1 (fun w ↦ w.nat 114 = s.nat 97 ∧ Keeps s w 114 114) := by
  unfold Exec
  simp [Cmd.run,Op.apply,State.tick,State.putN]
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro i hi
  exact update_of_ne (by omega : i ≠ 114) _ _

variable (p : Ports k t) (hv : Valid k D.u D.σ N)
    (hp : ∀ g : Groups k, count N g ≤ k) (e : Coord k N (Private k) ↪ Fin t)
    (he : ∀ d, (e d).val = Layout.guideIndex d)

include hv hp he in
lemma scanRow_spec (h : Inputs D N ω s) (hj : j ≤ L k) (hl : s.nat 126 = j)
    (hi : s.nat 120 = D.row x j) :
    Exec p scanRow s (scanTicks k) (fun w ↦
      Selected D N (colors (drawBlock e rates ω)) x j w ∧ Keeps s w 96 114) := by
  have hm : j ∈ levels k := mem_range.mpr (by omega)
  have hh := h.keep (w := s.tick) (frame_of_keeps ((Keeps.refl s 96 127).tick) le_rfl le_rfl)
  apply Exec.seq (header_spec p hh hj hl hi)
  rintro v ⟨h₁,h₂,h₃,hf⟩
  apply Exec.seq (savePointer p v.tick)
  rintro w ⟨hw,hg⟩
  have ha : Keeps s w 96 114 :=
    (hf.untick.widen le_rfl (by decide)).trans (hg.untick.widen (by decide) le_rfl)
  have hb := h.keep (frame_of_keeps ha le_rfl (by decide))
  have hr := read D N hb.tables x hj
  have h₄ : w.nat 97 = D.header x j := (hg.untick.nat _ (by decide)).trans h₂
  rw [← h₄] at hr
  apply (run_winningCenter p w D.space.positive hv hm hb.ready.cache hr (models D N x j)
    hp e he hb.ready.one hb.ready.zero hb.rounded hb.ready.base hb.ready.width
    ((hg.untick.nat _ (by decide)).trans h₁) ((hg.untick.nat _ (by decide)).trans h₃)).post
  rintro y ⟨hy,hz,hk⟩
  exact ⟨⟨(hk.nat _ (by decide)).trans (hw.trans h₂),hy,hz⟩,ha.trans (hk.widen le_rfl (by decide))⟩

def lookup := op (.succ 115 114) ;; op (.loadN 115 115) ;;
  op (.succ 117 114) ;; op (.succ 117 117) ;; incBy 117 9 ;; incBy 117 9 ;;
  incBy 117 100 ;; op (.loadN 117 117)

lemma lookup_run (s : State) (hs : 256 ≤ s.nat 114) :
    Exec p lookup s (15 + 4*s.nat 9 + 2*s.nat 100) (fun w ↦
      w.nat 115 = s.nat (s.nat 114 + 1) ∧
      w.nat 117 = s.nat (s.nat 114 + 2 + s.nat 9 + s.nat 9 + s.nat 100) ∧
      Keeps s w 115 117) := by
  unfold Exec lookup
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,Op.apply,Option.bind_some,
    Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,Op.apply,Option.bind_some,
    Cmd.run,run_incBy,Option.bind_some,Cmd.run,run_incBy,Option.bind_some,
    Cmd.run,run_incBy,Option.bind_some,Cmd.run,Op.apply]
  refine ⟨_,rfl,?_,?_,?_,?_,fun _ _ ↦ rfl,rfl,rfl⟩
  · simp [advance,State.tick,State.putN]
    omega
  · simp (disch := omega) [State.tick,State.putN,advance,update_of_ne]
  · simp (disch := omega) [State.tick,State.putN,advance,update_of_ne]
  intro a ha
  simp (disch := omega) only [State.tick,State.putN,advance,update_of_ne]

include hv in
lemma lookup_spec (h : Inputs D N ω s) (hj : j ≤ L k) (hs : Selected D N z x j s) :
    Exec p lookup s (15 + 6*stride k) (fun w ↦
      w.nat 115 = groupNumber (D.key x j) ∧
      w.nat 117 = D.rank (center D N z j x) ∧ Keeps s w 115 117) := by
  have hh : 256 ≤ s.nat 114 := hs.pointer.symm ▸ Geometry.addr_large ..
  have hl := hs.win.1
  have hk := (models D N x j).len
  have hn : j ∈ levels k := mem_range.mpr (by omega)
  have he : s.nat 9 = stride k := h.ready.stride
  apply (lookup_run p s hh).mono
  · have := Geometry.linear_le D.space.positive
    omega
  rintro w ⟨hw,hy,hf⟩
  have ht := h.tables.list x j hj
  rw [hs.pointer] at hw hy
  refine ⟨hw.trans ht.key,?_,hf⟩
  have ha := ht.label _ (listed_mem D N _ hl)
  rw [position_listed D N _ hl,ranked_eq D N z hv hn hs.win] at ha
  have hb : D.header x j + 2 + s.nat 9 + s.nat 9 + s.nat 100 = D.entry x j (s.nat 100) := by
    unfold Input.entry Input.header addr
    omega
  rw [hy,hb,ha]

def evaluate := offsets ;; scanRow ;; lookup ;; packed 118 115 2 117
def evalTicks (k : ℕ) :=
  1+offsetTicks k+(1+scanTicks k+(1+(15+6*stride k)+10*stride k))

lemma Inputs.tick (h : Inputs D N ω s) : Inputs D N ω s.tick :=
  h.keep (frame_of_keeps ((Keeps.refl s 96 127).tick) le_rfl le_rfl)

include hv hp he in
lemma evaluate_spec (h : Inputs D N ω s) (i : S) (hj : j ≤ L k)
    (hl : s.nat 126 = j) (hi : s.nat 127 = D.label i) :
    Exec p evaluate s (evalTicks k) (fun w ↦
      let u := colors (drawBlock e rates ω)
      w.nat 120 = D.row (D.v i) j ∧ w.nat 121 = idOffset D i j ∧
      w.nat 118 = winnerID k D.u D.σ (center D N u) D.onto D.order j (D.v i) ∧
      w.real 100 = F k D.u D.σ N u j (D.v i) ∧ Keeps s w 96 121) := by
  let u := colors (drawBlock e rates ω)
  apply Exec.seq (offsets_spec p h.tick i hj hl hi)
  rintro v ⟨ha,hb,hf⟩
  have hv' := h.keep (frame_of_keeps hf.untick (by decide) (by decide))
  apply Exec.seq (scanRow_spec p hv hp e he hv'.tick hj
    ((hf.untick.nat _ (by decide)).trans hl) ha)
  rintro w ⟨hw,hg⟩
  have hw' := hv'.keep (frame_of_keeps hg.untick le_rfl (by decide))
  apply Exec.seq (lookup_spec u p hv hw'.tick hj (x := D.v i) ⟨hw.pointer,hw.score,hw.win⟩)
  rintro y ⟨hy,hr,ht⟩
  have hy' := hw'.keep (frame_of_keeps ht.untick (by decide) (by decide))
  have hm : j ∈ levels k := mem_range.mpr (by omega)
  have hx : y.nat 115 < Geometry.dim k := by
    rw [hy]
    have hh : groupNumber (D.key (D.v i) j) < 256*(k+1) :=
      Layout.groupTag_lt D.space.positive (family D.u D.σ hm (D.v i)).2
    have := Geometry.dim_large D.space.positive
    omega
  have hd : y.nat 117 < y.nat 2 := by
    rw [hr,hy'.ready.size]
    exact (D.rank_lt _).trans_le D.size
  have hu : y.nat 115 * y.nat 2 + y.nat 117 ≤ stride k := by
    apply (Geometry.packed_lt hx hd).le.trans
    rw [hy'.ready.size]
    exact (Nat.mul_le_mul_left _ (by have := D.bounds; omega : k ≤ Geometry.dim k)).trans
      (Geometry.dim_square k)
  apply (packed_spec p y (by decide : 115 ≠ 118) (by decide : 2 ≠ 118) (by decide : 117 ≠ 118)
    (hx.le.trans (Geometry.dim_le k)) hu).post
  rintro a ⟨hd',hc⟩
  rw [hy,hy'.ready.size,hr] at hd'
  have he' : Keeps w a 115 118 := (ht.untick.widen le_rfl (by decide)).trans
    (hc.widen (by decide) le_rfl)
  have hq : Keeps v a 96 118 := (hg.untick.widen le_rfl (by decide)).trans
    (he'.widen (by decide) le_rfl)
  exact ⟨(hq.nat _ (by decide)).trans ha,(hq.nat _ (by decide)).trans hb,hd',
    (he'.real _ (by decide)).trans hw.score,
    (hf.untick.widen (by decide) le_rfl).trans (hq.widen le_rfl (by decide))⟩

end Winners

end RAM

end OnlineMetricMatching.RunningTime
