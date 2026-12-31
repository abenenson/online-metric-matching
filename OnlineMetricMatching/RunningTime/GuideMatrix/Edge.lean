module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Operands

/-!
# Computing a single entry of the priced matrix

The hinge setup reuses the finite hinge count from the guide calculation.
After the exact distance routine returns, only the price of the server
is added. No request price enters the edge.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

variable {l r : Fin b} {idx : Fin n}

lemma kept_of_frame {d : ℕ} (hf : Frame d s t) (hd : 106 ≤ d) : Keeps s t 96 159 :=
  ⟨fun i hi ↦ hf.nat i (by unfold Safe; omega),fun i hi ↦ hf.real i (by unfold Safe; omega),
    hf.draws,hf.remaining⟩

omit [MetricSpace X] [Fintype X] in
lemma keeps_live (h : Keeps s t 96 159) : Kept g i s t :=
  ⟨fun j hj _ ↦ h.nat j hj.1,fun j hj _ ↦ h.real j hj.1,h.draws,h.remaining⟩

def loadPair :=
  seq (op (.copyN 96 165)) <| seq (op (.copyN 98 134)) <| seq (op (.copyN 99 135)) <|
    seq (op (.copyR 98 136)) (op (.copyR 99 137))

lemma loadPair_ok (ports : Ports k T) (s : State) :
    Exec ports loadPair s 9 (fun t ↦ (Keeps s t 96 99 ∧ t.nat 96 = s.nat 165 ∧ t.nat 97 = s.nat 97 ∧
        t.nat 98 = s.nat 134 ∧ t.nat 99 = s.nat 135 ∧ t.real 96 = s.real 96 ∧
        t.real 97 = s.real 97 ∧ t.real 98 = s.real 136 ∧ t.real 99 = s.real 137)) := by
  unfold Exec
  simp [loadPair,Cmd.run,Op.apply,State.tick,State.putN,State.putR,Nat.add_assoc]
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro j hj
    simp [Function.update_of_ne (show j ≠ 96 by omega),
      Function.update_of_ne (show j ≠ 98 by omega),Function.update_of_ne (show j ≠ 99 by omega)]

structure Args (g : Guide k X) (y z : X) (s t : State) : Prop where
  frame : Keeps s t 96 159
  server : t.real 133 = priceVal g z
  constants : Constants k t
  count : t.nat 96 = L k+1
  left : InputSite t 98 k g.u g.σ g.nets g.r y
  right : InputSite t 99 k g.u g.σ g.nets g.r z
  metric : t.real 97 = dist y z

def setupPair := seq operands (seq (hingeSetup 138) loadPair)
def setupTime (M : ℕ) := 1+operandTime M+(1+(18+4*M)+9)

lemma setup_ok (h : Ready g v x s) (hq : s.nat 231 = idx.val) (hr : s.nat 232 = r.val)
    (he : s.nat (s.nat 85+idx.val) = l.val) :
    Exec ports setupPair s (setupTime g.bound) (Args g (v l) (v r) s) := by
  have hh := h.tables
  have hb := hh.bounds
  have hk := (Keeps.refl s 96 159).tick
  apply Exec.seq (operands_ok (h.move (keeps_live hk)) (q := idx) (r := r) (l := l) hq hr he)
  intro t ht
  have hf := hk.trans (kept_of_frame ht.frame (by decide))
  have row := hh.row (keeps_live (g := g) (i := 233) hf.tick) (by decide)
    (idx.castLE h.data.small) ((hf.nat 231 (by decide)).trans hq)
  apply Exec.seq ((hingeSetup_ok (d := 138) row (by decide)).weaken
    (show 18+4*q k ≤ 18+4*g.bound by omega))
  rintro u ⟨hu,hlen,hp,hm⟩
  apply (loadPair_ok ports u).post
  rintro z ⟨hz,h96,h97,h98,h99,hp',hm',hx,hy⟩
  have f := (hf.tick.trans (kept_of_frame hu (by decide))).trans (hz.widen le_rfl (by decide))
  have ho := hh.row (keeps_live (g := g) (i := 233) f) (by decide) (idx.castLE h.data.small)
    ((f.nat 231 (by decide)).trans hq)
  refine ⟨f,(hz.real 133 (by decide)).trans ((hu.real 133 (by unfold Safe; decide)).trans ht.price),
    ⟨ho.one,ho.zero,h97.trans hlen,hp'.trans hp⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩,
    hm'.trans (hm.trans ht.gap)⟩
  · exact h96.trans (((hf.tick.trans (kept_of_frame hu (by decide))).nat 165
      (by decide)).trans hh.width)
  · have ha : t.nat 134 = rowBase g l := by
      simpa only [State.tick,hq,he] using ht.left
    rw [h98,hu.nat _ (by unfold Safe; decide)]
    change Rows z (t.nat 134) _ _ _ _ _ _
    rw [ha]
    exact (h.getRows l).keep f (by decide)
  · exact hx.trans ((hu.real 136 (by unfold Safe; decide)).trans ht.stopL)
  · have ha : t.nat 135 = rowBase g r := by
      simpa only [State.tick,hr] using ht.right
    rw [h99,hu.nat _ (by unfold Safe; decide)]
    change Rows z (t.nat 135) _ _ _ _ _ _
    rw [ha]
    exact (h.getRows r).keep f (by decide)
  · exact hy.trans ((hu.real 137 (by unfold Safe; decide)).trans ht.stopR)

def compute := seq setupPair (seq distance (op (.add 100 100 133)))
def edgeTime (k M : ℕ) := 1+setupTime M+(1+10^6*(k+1)^3+1)

lemma compute_ok (h : Ready g v x s) (hq : s.nat 231 = idx.val) (hr : s.nat 232 = r.val) :
    Exec ports compute s (edgeTime k g.bound) (fun t ↦
      Keeps s t 96 159 ∧ t.real 100 = edge g v (x idx.rev) r) := by
  obtain ⟨l,hl,he⟩ := h.data.requests idx
  have hk := (Keeps.refl s 96 159).tick
  apply Exec.seq (setup_ok (h.move (keeps_live hk)) (idx := idx) (r := r) (l := l) hq hr he)
  intro t ht
  have h₀ := (Keeps.refl t 1 1).tick
  have hd := run_distance ports t.tick h.tables.space h.data.valid ht.constants.tick ht.count
    (ht.left.keep h₀ (by decide) (by decide)) (ht.right.keep h₀ (by decide) (by decide)) ht.metric
  apply Exec.seq (hd.weaken (distanceTicks_le h.tables.space.positive))
  rintro u ⟨hu,hf⟩
  have hz := (hf.real 133 (by decide)).trans ht.server
  refine ⟨_,rfl,le_rfl,?_,?_⟩
  · apply ((hk.trans ht.frame).tick.trans (hf.widen (by decide) (by decide))).trans
    exact ⟨fun _ _ ↦ rfl,fun _ hi ↦ Function.update_of_ne (by omega) _ _,rfl,rfl⟩
  · simp [State.putR,State.tick,hu,hz,hl,edge]

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
