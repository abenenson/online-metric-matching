module

public import OnlineMetricMatching.RunningTime.GuideTables.Weights

/-!
# Private guide coordinates

The stop uses tag zero, and the tilt at split j uses tag j+1. Addresses
match the rectangular tape layout. Both endpoints of a cached uniform
are allowed by the inverse CDF command.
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

def rateExpr := prodR (cast (lit 100)) (logarithm (cast (reg 164)))
def cubeExpr := times (times (reg 26) (reg 26)) (reg 26)
def scalarExpr (tag : E) :=
  plus (plus (plus (plus (plus (lit 128) (lit 128)) (lit 2)) cubeExpr)
      (times (reg 230) (reg 26))) tag

def convert (d : ℕ) :=
  seq (op (.copyR 96 d)) <| seq (op (.copyR 97 (d+1))) <|
    seq drawCoin (op (.copyR d 100))

def coin (tag : E) := binary convert rateExpr (fetch (scalarExpr tag))

lemma rate_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+1 ≤ 159) :
    Gives p₀ g.bound a s d rateExpr V (rate k 1) := by
  have he : rate k 1 = ((100 : ℕ) : ℝ) * Real.log (K k) := by simp [rate]
  have hh : (s.nat 164 : ℝ) = K k := by simp [h.logSize,K]
  rw [he]
  apply prodR_ok (cast_ok (lit_ok (by omega) (by decide)) hl (by omega)) _ hl (by omega) (by omega)
  apply log_ok _ (by omega) hd (K_pos k)
  rw [← hh]
  exact cast_ok (reg_ok hd (by unfold Safe; omega)) (by omega) hd

lemma scalar_ok {e : E} (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+2 ≤ 159)
    (he : Gives p₀ g.bound a s (d+1) e N i) (hi : i ≤ L k+1) :
    Gives p₀ g.bound a s d (scalarExpr e) N (scalar g i) := by
  have hb := h.bounds
  have hg := Layout.guide_lt h.space.positive g.r
  have ht := Nat.mul_le_mul_right (Layout.stride k) hg.le
  rw [← sq] at ht
  have hw : ∀ n, n ≤ 159 → Gives p₀ g.bound a s n (reg 26) N (Layout.stride k) := by
    intro n hn
    rw [← h.stride]
    exact reg_ok hn (by unfold Safe; omega)
  have hc : Gives p₀ g.bound a s (d+1) cubeExpr N (Layout.stride k ^ 3) := by
    rw [pow_succ,sq]
    apply times_ok _ (hw _ hd) (by omega) (by omega) (by omega) (by rw [← sq]; omega) (by omega)
    exact times_ok (hw _ (by omega)) (hw _ hd) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hr : Gives p₀ g.bound a s (d+1) (times (reg 230) (reg 26)) N
      (g.r.val * Layout.stride k) := by
    rw [← h.guide]
    exact times_ok (reg_ok (by omega) (by unfold Safe; omega)) (hw _ hd)
      (by omega) (by omega) (by omega) (by rw [h.guide]; omega) (by omega)
  unfold scalar
  simp only [← Nat.add_assoc]
  apply plus_ok _ he hl (by omega) (by omega) (by omega)
  apply plus_ok _ hr hl (by omega) (by omega) (by omega)
  apply plus_ok _ hc hl (by omega) (by omega) (by omega)
  exact plus_ok (plus_ok (lit_ok (i := 128) (by omega) (by decide))
    (lit_ok (i := 128) (by omega) (by decide)) hl (by omega) (by omega) (by omega))
    (lit_ok (i := 2) (by omega) (by decide)) hl (by omega) (by omega) (by omega)

lemma rate_positive (k : ℕ) : 0 < rate k 1 := by
  have := Real.log_pos (show 1 < K k by linarith [K_ge k])
  simp [rate,this]

lemma convert_ok {b z : ℝ} {M : ℕ} (hb : 0 < b)
    (hd : d ≤ 159) (hl : 106 ≤ d) (ho : s.nat 3 = 1) (hz : s.nat 4 = 0)
    (hr : s.real d = b) (hu : s.real (d+1) = clamp z) :
    Exec p₀ (convert d) s (unitCost M) (fun t ↦ Frame d s t ∧ t.real d = uniformToCoin b z) := by
  let r := ((s.tick.tick.putR 96 b).tick.tick.putR 97 (clamp z)).tick
  obtain ⟨t,ht,hm,hc,hn,hj,hq,hf⟩ := exec_drawCoin p₀ r ho hz hb
    (by simp [r,State.tick,State.putR]) (by simp [r,State.tick,State.putR] : r.real 97 = clamp z)
  refine ⟨t.tick.putR d (t.real 100),?_,?_,?_,by simp [State.putR,hc]⟩
  · have hd' : d+1 ≠ 96 := by omega
    unfold convert
    rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,Op.apply,
      Option.bind_some,Cmd.run]
    simp only [r,State.tick,State.putR,hr,hu,Function.update_of_ne hd'] at ht ⊢
    rw [ht,Option.bind_some,Cmd.run,Op.apply]
    rfl
  · simp only [r,State.tick,State.putR,unitCost] at hm ⊢
    omega
  · apply Frame.putR _ (by unfold Safe; omega)
    apply Frame.trans _ (Frame.tick t)
    refine ⟨fun i _ ↦ congrFun hn i,fun i hi ↦ ?_,hj,hq⟩
    unfold Safe at hi
    rw [hf i (by omega)]
    simp [r,State.tick,State.putR,Function.update_of_ne (show i ≠ 96 by omega),
      Function.update_of_ne (show i ≠ 97 by omega)]

lemma coin_ok {e : E} (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (he : Gives p₀ g.bound a s (d+1+1) e N i) (hi : i ≤ L k+1) :
    Gives p₀ g.bound a s d (coin e) V (uniformToCoin (rate k 1) (g.tape i)) := by
  have hu : Gives p₀ g.bound a s (d+1) (fetch (scalarExpr e)) V (clamp (g.tape i)) := by
    rw [← h.cache _ hi]
    exact fetch_ok (scalar_ok h ha (by omega) hd he hi) (by omega) (by omega)
      (by unfold Safe scalar; omega)
  apply (rate_ok h ha hl (by omega)).binaryOp hu hl
    (fun hf ↦ hf.real _ (by unfold Safe; omega))
  intro t ht hr hz
  have hh := h.move ht ha
  exact convert_ok (rate_positive _) (by omega) (by omega) hh.one hh.zero hr hz

lemma tilt_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) :
    Gives p₀ g.bound a s d (coin (plus (reg j) (lit 1))) V
      (clamp (g.coins.tilt (s.nat j))) := by
  have hb := h.bounds
  have hj' := mem_range.mp hj
  rw [h.tilt _ hj,Tree.Plan.clamp_eq (uniformToCoin_mem (rate_positive _) _)]
  exact coin_ok h ha hl hd (plus_ok (reg_ok (by omega) hs) (lit_ok hd (by decide))
    (by omega) (by omega) (by omega) (by omega)) (by omega)

lemma stopCoin_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159) :
    Gives p₀ g.bound a s d (coin (lit 0)) V (clamp g.coins.stop) := by
  rw [h.stop,Tree.Plan.clamp_eq (uniformToCoin_mem (rate_positive _) _)]
  exact coin_ok h ha hl hd (lit_ok (by omega) (by decide)) (by omega)

end OnlineMetricMatching.RunningTime.RAM.Tables
