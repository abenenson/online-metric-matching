module

public import OnlineMetricMatching.RunningTime.GuideTables.Coins

/-!
# Exact prices from the geometry and the common tape

The hinge count is computed from q. Its adequacy follows from the upper
bound for the actual slope in the normalized space. The terminal sum uses
the same scores as the hierarchy, including on ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}

def hingeSetup (d : ℕ) :=
  seq (literal 97 4) <| seq (incBy 97 162) <| seq (incBy 97 162) <|
    seq (op (.cast 96 161)) (op (.copyR 97 d))

def hinges := unary fun d ↦ seq (hingeSetup d) (seq hingeSum (op (.copyR d 100)))

lemma hingeSetup_ok (h : Row g x s) (hl : 106 ≤ d) :
    Exec p₀ (hingeSetup d) s (18+4*q k) (fun t ↦ Frame d s t ∧
      t.nat 97 = hingeCount k ∧ t.real 96 = m k ∧ t.real 97 = s.real d) := by
  unfold Exec hingeSetup
  rw [Cmd.run,run_literal,Option.bind_some,Cmd.run,run_incBy,Option.bind_some,
    Cmd.run,run_incBy,Option.bind_some,Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Op.apply]
  refine ⟨_,rfl,?_,⟨fun i hi ↦ ?_,fun i hi ↦ ?_,rfl,rfl⟩,?_,?_,?_⟩
  · simp [State.tick,advance,State.putN,State.putR,h.window]; omega
  · unfold Safe at hi
    simp [State.tick,advance,State.putN,State.putR,Function.update_of_ne (show i ≠ 97 by omega)]
  · unfold Safe at hi
    simp [State.tick,advance,State.putN,State.putR,Function.update_of_ne (show i ≠ 97 by omega),
      Function.update_of_ne (show i ≠ 96 by omega)]
  · simp [State.tick,advance,State.putN,State.putR,h.window,hingeCount]; omega
  · simp [State.tick,advance,State.putN,State.putR,h.period,m]
  · simp [State.tick,advance,State.putN,State.putR,show d ≠ 96 by omega]

lemma hinges_ok {e : E} {v : ℝ} (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d)
    (hd : d ≤ 159) (he : Gives p₀ g.bound a s d e V v) (hv : v ≤ R (hingeCount k) / m k) :
    Gives p₀ g.bound a s d (hinges e) V (Phi k v) := by
  apply he.unaryOp hl
  intro t ht hx
  have hb := h.bounds
  have hp := hingeSetup_ok (p₀ := p₀) (h.move (ht.trans (.tick t)) ha) (d := d) (by omega)
  refine Exec.weaken (Exec.seq hp (B := 1+(7+9*hingeCount k)+1) ?_) ?_
  · rintro u ⟨hu,hn,hm,hw⟩
    have hr := h.move ((ht.trans (.tick _)).trans (hu.lower hl)) ha
    apply Exec.seq (run_hingeSum p₀ u.tick hr.one hr.zero hn hm (hw.trans hx) hv)
    rintro z ⟨hz,hn',hj,hq,hf⟩
    refine ⟨_,rfl,le_rfl,?_,?_⟩
    · apply Frame.putR _ (by unfold Safe; omega)
      apply Frame.trans _ (Frame.tick z)
      apply ((Frame.tick t).trans hu).trans
      exact ⟨fun i _ ↦ congrFun hn' i,fun i hi ↦ hf i (by unfold Safe at hi; omega),hj,hq⟩
    · simp [V,State.tick,State.putR,hz]
  · have he' : 2*q k + 4 ≤ g.bound := by rw [← hingeCount]; omega
    unfold unitCost hingeCount
    omega

def pricedSplit (d j : ℕ) :=
  prodR (dyadic (reg j))
    (sumR (prodR (slope (d+1) j) (fetch (cell 27 j)))
      (prodR (hinges (slope (d+1+1) j)) (coin (plus (reg j) (lit 1)))))

def pricedTerm (g : Guide k X) (x : X) (j : ℕ) :=
  R j * (p k g.u g.σ g.r j x * F k g.u g.σ g.nets g.coins.color j x +
    Phi k (p k g.u g.σ g.r j x) * clamp (g.coins.tilt j))

lemma split_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+14 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) :
    Gives p₀ g.bound a s d (pricedSplit d j) V (pricedTerm g x (s.nat j)) := by
  unfold pricedTerm
  apply prodR_ok (radius_ok h ha hl (by omega) hj hs) _ hl (by omega) (by omega)
  apply sumR_ok _ _ (by omega) (by omega) (by omega)
  · apply prodR_ok (slope_ok h ha (by omega) (by omega) hj hs) _ (by omega) (by omega) (by omega)
    rw [← h.score _ hj]
    exact fetch_ok (cell_ok h ha (by omega) (by omega) (by decide) hj hs)
      (by omega) (by omega) (by have := h.highSlot 27 (pos g x (s.nat j)); unfold Safe; omega)
  · exact prodR_ok (hinges_ok h ha (by omega) (by omega)
      (slope_ok h ha (by omega) (by omega) hj hs) (p_upper h.space _ _ _ _ _).le)
      (tilt_ok h ha (by omega) (by omega) hj hs) (by omega) (by omega) (by omega)

def fullPrice (d : ℕ) :=
  sumR (total (pricedSplit (d+1)) d) (prodR (stopWeight (d+1)) (coin (lit 0)))

lemma price_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+15 ≤ 159) :
    Gives p₀ g.bound a s d (fullPrice d) V (price k g.u g.σ g.nets g.r g.coins x) := by
  have hb := h.bounds
  unfold price
  apply sumR_ok _ _ hl (by omega) (by omega)
  · apply total_ok (f := pricedTerm g x) hl ha (by omega) h.zero h.count (by omega)
    intro i hi t ht he
    rw [← he] at hi ⊢
    exact split_ok (h.move ht ha) (by omega) le_rfl (by omega) (mem_range.mpr hi)
      (by unfold Safe; omega)
  · exact prodR_ok (stop_ok h ha (by omega) (by omega)) (stopCoin_ok h ha (by omega) (by omega))
      (by omega) (by omega) (by omega)

end OnlineMetricMatching.RunningTime.RAM.Tables
