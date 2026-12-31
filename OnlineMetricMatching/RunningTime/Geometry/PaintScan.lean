module

public import OnlineMetricMatching.RunningTime.Geometry.PreviousRows

/-!
# Executing the greedy color choice

Visit candidate colors in descending order, retaining each available
one. The final hit is the least unused color. One pass over the rows
therefore both accepts uncovered centers and paints them in rank order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr SegmentGuides
open Scales (L)
open scoped Classical
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]
variable {D : Input k X S} {s t : State}

open Finset
variable {x : X} {j : ℕ}

def conflicts (D : Input k X S) (x : X) (j c : ℕ) :=
  (prior D j x (16 * R j)).filter fun y ↦ mark D j y = c+1

lemma conflicts_iff (D : Input k X S) (x : X) (j c : ℕ) :
    (conflicts D x j c).Nonempty ↔ c ∈ forbidden D j x := by
  rw [conflicts,filter_nonempty_iff,mem_forbidden]

def descending := nat 2 - reg 173
def clashCount := siteSum 175 (inRange (fixed 16 * radiusAt) * equals priorMark descending)
def unused := Expr.le clashCount (fixed 0)
def leastPaint := lastHit 2 173 unused descending

lemma val_descending (h : Loaded D s) {i c : ℕ} (hi : s.real 173 = i)
    (hc : k = i + (c+1)) : descending.val s = ↑(c+1) := by
  rw [descending,val_sub,val_nat,h.k_eq,val_reg,hi,hc,Nat.cast_add,add_sub_cancel_left]

lemma val_clashCount (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) {i c : ℕ} (hi : s.real 173 = i) (hc : k = i + (c+1)) :
    clashCount.val s = (conflicts D x j c).card := by
  apply val_siteCount h.toLoaded h.ranked
  intro y z
  have hb := h.bound 175 (by decide) (by decide) (D.rank y) z
  have he' : (bindPair s 175 (D.rank y) z).real 172 = D.row x j := by
    rw [bind_other (by decide),he]
  have hi' : (bindPair s 175 (D.rank y) z).real 173 = i := by
    rw [bind_other (by decide),hi]
  have hy : (bindPair s 175 (D.rank y) z).real 175 = D.rank y := by simp
  rw [val_mul,val_inRange hb he' hj (hp.bound _ _ _) hy,val_equals,
    val_priorMark hb.toLoaded he' hj (hp.bound _ _ _) hy,val_descending hb.toLoaded hi' hc,
    Nat.cast_inj,val_mul,val_radiusAt hb.toLoaded he' hj,val_fixed,flag_and,
    conflicts,mem_filter]
  norm_num
  by_cases hl : D.rank y < D.rank x
  · rw [previous,ite_eq_left hl]
  have hn : y ∉ prior D j x (16 * R j) := fun e ↦ hl ((mem_prior D).mp e).2.2.1
  simp [hn]

lemma val_unused (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) {i c : ℕ} (hi : s.real 173 = i) (hc : k = i + (c+1)) :
    unused.val s = flag (c ∉ forbidden D j x) := by
  rw [unused,val_test,val_clashCount h he hj hp hi hc,val_fixed,Nat.cast_le,
    ← not_lt,card_pos,conflicts_iff]

lemma Loaded.k_count (h : Loaded D s) : min (s.nat 9) (s.nat 2) = k := by
  have := linear_le D.space.positive
  rw [h.width,h.k_eq,min_eq_right (by omega)]

lemma val_leastPaint (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) : leastPaint.val s = ↑(missing (forbidden D j x)+1) := by
  let c := missing (forbidden D j x)
  have hc : c < k := missing_lt D j x
  let l := k - (c+1)
  have heq : k = l + (c+1) := by unfold l; omega
  have hh (i b z) (hb : k = i + (b+1)) :
      unused.val (bindPair s 173 i z) = flag (b ∉ forbidden D j x) :=
    val_unused (h.bound _ (by decide) (by decide) i z)
      (by rw [bind_other (by decide),he]) hj (hp.bound _ _ _) (i := i) (by simp) hb
  refine val_lastHit h.toLoaded.k_count (show l < k by omega) ?_ ?_
  · intro z
    rw [hh l c z heq,val_descending (h.toLoaded.bound 173 (by decide) (by decide) l z)
      (i := l) (by simp) heq]
    simp [flag,c,missing_notMem]
  intro i hli hi z
  have hm : k - (i+1) ∈ forbidden D j x := mem_of_lt_missing (show k - (i+1) < c by omega)
  rw [hh i (k - (i+1)) z (by omega)]
  simp [flag,hm]

def paintScan := Expr.le blockers (fixed 0) * leastPaint

lemma val_paintScan (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) : paintScan.val s = mark D j x := by
  rw [paintScan,val_mul,val_test,val_blockers h he hj hp,val_fixed,Nat.cast_le,
    ← not_lt,card_pos,val_leastPaint h he hj hp,mark_eq]
  by_cases e : (prior D j x (R j / 8)).Nonempty <;> simp [flag,e]

theorem paint_spec (p : Ports k T) (h : Groups D s) :
    Exec p (fill 177 .number paintScan) s (fillCost 177 paintScan k)
      (fun t ↦ Pass k 177 .number s t ∧ Rows D 177 (decision D) t) := by
  refine fill_rows p h.toLoaded _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    exact (mark_le D l y).trans (by have := linear_le D.space.positive; omega)
  intro t ht _ hf y l hl he
  rw [clip_eq he (D.row_small y hl).le] at hf
  exact val_paintScan (h.pass ht (by decide)) he hl (earlier_of_filled hf hl)

end OnlineMetricMatching.RunningTime.RAM.Geometry
