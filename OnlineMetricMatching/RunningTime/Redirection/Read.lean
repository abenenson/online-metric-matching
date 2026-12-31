module

public import OnlineMetricMatching.RunningTime.Redirection.Route

/-!
# Reading the guide of a split

The route scan uses only two temporary addresses and a few counters.
All other natural cells are preserved. The lookup bound uses one common
cap for bases, row and column numbers and strides.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

namespace Route

variable {k T b M i j : ℕ} {p : Ports k T} {s t : State}

variable {D : Data b}

lemma Frame.refl (s : State) : Frame s s := ⟨fun _ _ _ _ _ ↦ rfl,rfl,rfl,rfl⟩

lemma Frame.trans {r : State} (a : Frame s r) (b : Frame r t) : Frame s t :=
  ⟨fun j h l u v ↦ (b.nat j h l u v).trans (a.nat j h l u v),b.real.trans a.real,
    b.draws.trans a.draws,b.remaining.trans a.remaining⟩

lemma Frame.high (a : Frame s t) (j : ℕ) (hj : 30 < j) : t.nat j = s.nat j :=
  a.nat _ (by omega) (by omega) (by omega) (by omega)

lemma Stored.keep (h : Stored D M s) (a : Frame s t) : Stored D M t := by
  have same (r : ℕ) (hr : r = 21 ∨ r = 24 ∨ r = 27 ∨ r = 28) : t.nat r = s.nat r :=
    a.nat _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,(a.high _ (by decide)).trans h.width,?_,h.width_le,h.height_le,
    h.row_le,h.rank_le,h.guide_le,?_,?_,?_,?_⟩
  · exact (a.nat _ (by decide) (by decide) (by decide) (by decide)).trans h.zero
  · exact (a.nat _ (by decide) (by decide) (by decide) (by decide)).trans h.row
  · exact (a.nat _ (by decide) (by decide) (by decide) (by decide)).trans h.request
  · exact (a.nat _ (by decide) (by decide) (by decide) (by decide)).trans h.height
  · intro r hr
    rw [same r hr]
    exact h.bases r hr
  · have := h.bases 28 (by decide)
    rw [same 28 (by decide),a.high _ (by omega),h.rank]
  · intro j hj
    have := h.bases 27 (by decide)
    rw [same 27 (by decide),a.high _ (by omega),h.ordinal j hj]
  · intro j hj
    have := h.bases 21 (by decide)
    rw [same 21 (by decide),a.high _ (by omega),h.target j hj]
  · intro i hi y
    have := h.bases 24 (by decide)
    rw [same 24 (by decide),a.high _ (by omega),h.ids i hi]

structure Read (s : State) (d v : ℕ) (t : State) : Prop extends Frame s t where
  value : t.nat d = v
  same : ∀ j, j ≠ d → j ≠ 1 → t.nat j = s.nat j

lemma read (p : Ports k T) (s : State) (d b w r c v : ℕ)
    (hd : 14 ≤ d ∧ d ≤ 20 ∨ d = 29 ∨ d = 30)
    (hb : b ≠ 1) (hw : w ≠ 1) (hr : r ≠ 1) (hc : c ≠ 1)
    (ab : 256 ≤ s.nat b ∧ s.nat b ≤ M) (aw : s.nat w ≤ M)
    (ar : s.nat r ≤ M) (ac : s.nat c ≤ M)
    (he : s.nat (s.nat b + s.nat r * s.nat w + s.nat c) = v) :
    Exec p (readN d b w r c) s (accessTime M) (Read s d v) := by
  have hi : index s b w r c ≠ 1 := by unfold index; omega
  refine ⟨_,run_readN p s hb hw hr hc d hi,?_,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · have := Nat.mul_le_mul ar (show 2+2*s.nat w ≤ 2+2*M by omega)
    simp only [advance,State.putN,addressTicks,accessTime]
    omega
  · intro j hj hl h1 h2
    simp [advance,State.putN,hj,show j ≠ d by omega]
  · simpa [advance,State.putN,index] using he
  · intro j hj hl
    simp [advance,State.putN,hj,hl]

structure Fetched (s : State) (y : Fin b) (t : State) : Prop extends Frame s t where
  value : t.nat 15 = y.val
  counter : t.nat 14 = s.nat 14
  prev : t.nat 20 = s.nat 20

lemma fetch_spec (p : Ports k T) (h : Stored D M s) (hj : j < D.height) (e : s.nat 14 = j) :
    Exec p fetch s (2+3*accessTime M) (Fetched s (D.destination j)) := by
  have l : D.request.val ≤ M := D.request.isLt.le.trans h.width_le
  obtain ⟨r,hr,tr,f⟩ := read p s 29 28 4 4 13 (D.rank D.request) (by decide)
    (by decide) (by decide) (by decide) (by decide) (h.bases _ (by decide))
    (by rw [h.zero]; omega) (by rw [h.zero]; omega) (h.request.le.trans l)
    (by simpa [h.zero,h.request] using h.rank)
  have u := h.keep f.toFrame
  obtain ⟨v,hv,tv,g⟩ := read p r 30 27 23 29 14 (D.guide j) (by decide)
    (by decide) (by decide) (by decide) (by decide) (u.bases _ (by decide))
    (u.height.le.trans h.height_le) (f.value.le.trans h.rank_le)
    (by rw [f.same _ (by decide) (by decide),e]; exact hj.le.trans h.height_le)
    (by rw [f.value,u.height,f.same 14 (by decide) (by decide),e,u.ordinal j hj])
  have w := u.keep g.toFrame
  obtain ⟨t,ht,tt,z⟩ := read p v 15 21 81 30 12 (D.destination j).val (by decide)
    (by decide) (by decide) (by decide) (by decide) (w.bases _ (by decide))
    (w.width.le.trans w.width_le) (g.value.le.trans (h.guide_le _ hj)) (w.row.le.trans w.row_le)
    (by rw [g.value,w.width,w.row,w.target j hj])
  refine ⟨t.tick.tick,?_,?_,⟨?_,z.value,?_,?_⟩⟩
  · rw [fetch,Cmd.run,run_tick hr,Option.bind_some,Cmd.run,run_tick (run_tick hv),
      Option.bind_some,run_tick (run_tick ht)]
  · simp only [State.tick]
    omega
  · have hf := (f.toFrame.trans g.toFrame).trans z.toFrame
    exact ⟨hf.nat,hf.real,hf.draws,hf.remaining⟩
  all_goals
    simp (disch := decide) only [State.tick,z.same,g.same,f.same]

end Route

end OnlineMetricMatching.RunningTime.RAM
