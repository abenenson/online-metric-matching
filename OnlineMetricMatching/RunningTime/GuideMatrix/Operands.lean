module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Data

/-!
# Operands for one priced edge

The chronological cursor is in 231 and the server label in 232. The
operands occupy 133 through 138, above the distance command's entire
workspace. The indirect request lookup precedes both table accesses.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

def requestLabel := load (plus (reg 85) (reg 231))
def baseExpr (label : E) := plus (block 230) (times label (reg 165))
def stopExpr (label : E) := fetch (plus (block 231) label)
def serverPrice := fetch (plus (block 232) (reg 232))
def leftBase := baseExpr requestLabel
def rightBase := baseExpr (reg 232)
def leftStop := stopExpr requestLabel
def rightStop := stopExpr (reg 232)
def normalized := fetch (plus (plus (reg 87) (times requestLabel (reg 81))) (reg 232))

variable {d : ℕ} {l r : Fin b} {q : Fin n}

lemma request_ok (h : Ready g v x s) (hq : s.nat 231 = q.val)
    (he : s.nat (s.nat 85+q.val) = l.val) (hl : 106 ≤ d) (hd : d+1 ≤ 159) :
    Gives ports g.bound 106 s d requestLabel N l.val := by
  have hb := h.tables.bounds
  have := h.data.small
  have := h.tables.sizeBound
  have := h.data.reqBase
  rw [← he,← hq]
  exact load_ok (plus_ok (reg_ok (by omega) (by unfold Safe; decide))
    (reg_ok hd (by unfold Safe; decide)) hl hl (by omega) (by omega))
    hl (by omega) (by unfold Safe; omega)

lemma base_ok {e : E} (h : Ready g v x s) (hl : 106 ≤ d) (hd : d+2 ≤ 159)
    (he : Gives ports g.bound 106 s (d+1) e N l.val) :
    Gives ports g.bound 106 s d (baseExpr e) N (rowBase g l) := by
  have hh := h.tables
  have hb := hh.bounds
  have := hh.sizeBound
  have hp := (Nat.mul_le_mul_right (L k+1) (l.isLt.le.trans hh.sizeBound)).trans
    hh.toConfig.stride.2
  unfold rowBase
  rw [← hh.width]
  exact plus_ok (block_of_regs hh.toConfig hh.base hh.step le_rfl hl hd (by decide))
    (times_ok he (reg_ok hd (by unfold Safe; decide)) (by omega) (by omega) (by omega)
      (by omega) (by rw [hh.width]; omega)) hl hl (by omega) (by rw [hh.width]; omega)

lemma stop_ok {e : E} (h : Ready g v x s) (hl : 106 ≤ d) (hd : d+2 ≤ 159)
    (he : Gives ports g.bound 106 s (d+1) e N l.val) :
    Gives ports g.bound 106 s d (stopExpr e) V (zVal g (v l)) := by
  have hh := h.tables
  have hb := hh.bounds
  have := hh.sizeBound
  rw [← h.stop]
  exact fetch_ok (plus_ok (block_of_regs hh.toConfig hh.base hh.step le_rfl hl hd
    (by decide)) he hl hl (by omega) (by omega)) hl (by omega)
      (by have := hh.highSlot 231 l; unfold Safe; omega)

lemma price_ok (h : Ready g v x s) (hr : s.nat 232 = r.val) :
    Gives ports g.bound 106 s 133 serverPrice V (priceVal g (v r)) := by
  have hh := h.tables
  have hb := hh.bounds
  have := hh.sizeBound
  have he : Gives ports g.bound 106 s 134 (reg 232) N r.val := by
    rw [← hr]
    exact reg_ok (by decide) (by unfold Safe; decide)
  rw [← h.price]
  exact fetch_ok (plus_ok (block_of_regs hh.toConfig hh.base hh.step le_rfl (by decide)
    (by decide) (by decide)) he (by decide) (by decide) (by decide) (by omega))
    (by decide) (by decide) (by have := hh.highSlot 232 r; unfold Safe; omega)

lemma metric_ok (h : Ready g v x s) (hq : s.nat 231 = q.val) (hr : s.nat 232 = r.val)
    (he : s.nat (s.nat 85+q.val) = l.val) :
    Gives ports g.bound 106 s 138 normalized V (dist (v l) (v r)) := by
  have hh := h.tables
  have hb := hh.bounds
  have := hh.sizeBound
  have := h.data.distBase
  have hd := Layout.dimensions hh.space.positive
  have hp := (Nat.mul_le_mul (l.isLt.le.trans hh.sizeBound) hh.sizeBound).trans
    (Nat.mul_le_mul hd.2.2.le hd.2.2.le)
  rw [← sq] at hp
  have hc : Gives ports g.bound 106 s 140 (reg 81) N b := by
    rw [← hh.count]
    exact reg_ok (by decide) (by unfold Safe; decide)
  have hw : Gives ports g.bound 106 s 139 (reg 232) N r.val := by
    rw [← hr]
    exact reg_ok (by decide) (by unfold Safe; decide)
  rw [← h.data.metric]
  exact fetch_ok (plus_ok (plus_ok (reg_ok (by decide) (by unfold Safe; decide))
    (times_ok (request_ok h hq he (by decide) (by decide)) hc (by decide) (by decide)
      (by decide) (by omega) (by omega)) (by decide) (by decide) (by decide) (by omega))
    hw (by decide) (by decide) (by decide) (by omega)) (by decide) (by decide)
      (by unfold Safe; omega)

def operands :=
  seq (serverPrice.code 133) <|
  seq (leftBase.code 134) <|
  seq (rightBase.code 135) <|
  seq (leftStop.code 136) <|
  seq (rightStop.code 137) <|
    normalized.code 138

def operandTime (M : ℕ) :=
  1+serverPrice.cost M+(1+leftBase.cost M+(1+rightBase.cost M+
    (1+leftStop.cost M+(1+rightStop.cost M+normalized.cost M))))

structure Loaded (g : Guide k X) (y z : X) (s t : State) : Prop where
  frame : Frame 133 s t
  price : t.real 133 = priceVal g z
  left : t.nat 134 = rowBase g (s.nat (s.nat 85+s.nat 231))
  right : t.nat 135 = rowBase g (s.nat 232)
  stopL : t.real 136 = zVal g y
  stopR : t.real 137 = zVal g z
  gap : t.real 138 = dist y z

lemma operands_ok (h : Ready g v x s) (hq : s.nat 231 = q.val) (hr : s.nat 232 = r.val)
    (he : s.nat (s.nat 85+q.val) = l.val) :
    Exec ports operands s (operandTime g.bound) (Loaded g (v l) (v r) s) := by
  have e₀ := price_ok (ports := ports) h hr
  have e₁ : Gives ports g.bound 106 s 134 leftBase N (rowBase g l) :=
    base_ok h (by decide) (by decide) (request_ok h hq he (by decide) (by decide))
  have e₂ : Gives ports g.bound 106 s 135 rightBase N (rowBase g r) := by
    apply base_ok h (by decide) (by decide)
    rw [← hr]
    exact reg_ok (by decide) (by unfold Safe; decide)
  have e₃ : Gives ports g.bound 106 s 136 leftStop V (zVal g (v l)) :=
    stop_ok h (by decide) (by decide) (request_ok h hq he (by decide) (by decide))
  have e₄ : Gives ports g.bound 106 s 137 rightStop V (zVal g (v r)) := by
    apply stop_ok h (by decide) (by decide)
    rw [← hr]
    exact reg_ok (by decide) (by unfold Safe; decide)
  have e₅ := metric_ok (ports := ports) h hq hr he
  apply Exec.seq (e₀ s.tick (.tick _))
  rintro t0 ⟨hf0,h0⟩
  have f0 := (Frame.tick s).trans hf0
  have p0 := f0
  apply Exec.seq (e₁ t0.tick ((p0.lower (by decide)).trans (.tick _)))
  rintro t1 ⟨hf1,h1⟩
  have f1 := (Frame.tick t0).trans hf1
  have p1 := p0.trans (f1.lower (by decide))
  apply Exec.seq (e₂ t1.tick ((p1.lower (by decide)).trans (.tick _)))
  rintro t2 ⟨hf2,h2⟩
  have f2 := (Frame.tick t1).trans hf2
  have p2 := p1.trans (f2.lower (by decide))
  apply Exec.seq (e₃ t2.tick ((p2.lower (by decide)).trans (.tick _)))
  rintro t3 ⟨hf3,h3⟩
  have f3 := (Frame.tick t2).trans hf3
  have p3 := p2.trans (f3.lower (by decide))
  apply Exec.seq (e₄ t3.tick ((p3.lower (by decide)).trans (.tick _)))
  rintro t4 ⟨hf4,h4⟩
  have f4 := (Frame.tick t3).trans hf4
  have p4 := p3.trans (f4.lower (by decide))
  apply (e₅ t4 (p4.lower (by decide))).post
  rintro t5 ⟨f5,h5⟩
  refine ⟨p4.trans (f5.lower (by decide)),?_,?_,?_,?_,?_,h5⟩
  · exact (f5.real 133 (by unfold Safe; decide)).trans
      ((f4.real 133 (by unfold Safe; decide)).trans
      ((f3.real 133 (by unfold Safe; decide)).trans
      ((f2.real 133 (by unfold Safe; decide)).trans
      ((f1.real 133 (by unfold Safe; decide)).trans (h0)))))
  · rw [hq,he]
    exact (f5.nat 134 (by unfold Safe; decide)).trans
      ((f4.nat 134 (by unfold Safe; decide)).trans
      ((f3.nat 134 (by unfold Safe; decide)).trans
      ((f2.nat 134 (by unfold Safe; decide)).trans (h1))))
  · rw [hr]
    exact (f5.nat 135 (by unfold Safe; decide)).trans
      ((f4.nat 135 (by unfold Safe; decide)).trans
      ((f3.nat 135 (by unfold Safe; decide)).trans (h2)))
  · exact (f5.real 136 (by unfold Safe; decide)).trans
      ((f4.real 136 (by unfold Safe; decide)).trans (h3))
  · exact (f5.real 137 (by unfold Safe; decide)).trans (h4)

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
