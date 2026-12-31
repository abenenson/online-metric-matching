module

public import OnlineMetricMatching.RunningTime.Geometry.Protection

/-!
# Cuts and consecutive segment numbers

Count free positions at or above a split, reduce modulo the period,
and compare with the offset. A second scan counts actual cuts strictly
above the split to recover the one-based ordinal.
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
open Scales (levels)
variable {x : X} {j : ℕ}

def freeAbove := levelCount (getN 179 otherLevel * Expr.le here (reg 173))

lemma free_eq (D : Input k X S) (x : X) (j : ℕ) :
    ((levels k).filter fun i ↦ i ∈ SegmentGuides.free k D.u x ∧ j ≤ i) =
    ((SegmentGuides.free k D.u x).filter (j-1 < ·)) := by
  ext i
  simp only [SegmentGuides.free,levels,positions,mem_filter,mem_range,mem_Icc]
  by_cases hp : protects k D.u i x <;> simp [hp]
  omega

lemma val_freeAbove (h : Loaded D s) (hf : Rows D 179 (freeBit D) s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    freeAbove.val s = SegmentGuides.count k D.u (j-1) x := by
  rw [SegmentGuides.count,← free_eq D x j]
  apply val_levelCount h
  intro i hi z
  have hb := h.bound 173 (by decide) (by decide) i z
  have he' : (bindPair s 173 i z).real 172 = D.row x j := by rw [bind_other (by decide),he]
  have ht := (hf.bound 173 i z).read hb (val_otherLevel hb he' hj (i := i) (by simp)) hi
  rw [val_mul,ht,val_test,val_here hb he' hj,val_reg,bind_index,freeBit,← flag_cast,flag_and,
    Nat.cast_le]

lemma count_small (D : Input k X S) (x : X) (j : ℕ) :
    SegmentGuides.count k D.u j x < stride k := by
  have hn : SegmentGuides.count k D.u j x ≤ L k := by
    unfold SegmentGuides.count SegmentGuides.free positions
    exact card_filter_le _ _ |>.trans ((card_filter_le _ _).trans (by simp))
  exact hn.trans_lt (D.bounds.2.trans (dim_le k))

def cutTest := getN 179 (reg 172) * equals (residue freeAbove (nat 161)) (nat 11)
def cutValue (D : Input k X S) (x : X) (j : ℕ) := (D.key x j).2.toNat

lemma cutValue_eq (D : Input k X S) (x : X) (j : ℕ) :
    (cutValue D x j : ℝ) = flag (cut k D.u D.σ j x) := by
  by_cases h : cut k D.u D.σ j x <;> simp [flag,cutValue,Input.key,group,h]

lemma val_cut (h : Loaded D s) (hf : Rows D 179 (freeBit D) s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    cutTest.val s = cutValue D x j := by
  have hr := val_residue h.toSetup (val_freeAbove h hf he hj)
    (b := nat 161) (by simp [h.m_eq]) (period_pos k) (count_small D x _)
  rw [cutTest,val_mul,hf.read h (a := reg 172) he hj,freeBit,← flag_cast,val_equals,
    hr,val_nat,h.offset,Nat.cast_inj,flag_and,cutValue_eq,cut]

theorem cuts_spec (p : Ports k T) (h : Loaded D s) (hf : Rows D 179 (freeBit D) s) :
    Exec p (fill 171 .number cutTest) s (fillCost 171 cutTest k)
      (fun t ↦ Pass k 171 .number s t ∧ Rows D 171 (cutValue D) t) := by
  refine fill_rows p h _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    have := linear_le D.space.positive
    unfold cutValue
    cases (D.key y l).2 <;> simp
    omega
  intro t ht hb _ y l hl he
  exact val_cut hb (hf.pass ht (by decide)) he hl

def segmentTest := fixed 1 + levelCount (getN 171 otherLevel *
  Expr.le (here + fixed 1) (reg 173))
def segmentValue (D : Input k X S) (x : X) (j : ℕ) := ordinal k D.u D.σ j x

lemma segment_eq (D : Input k X S) (x : X) (j : ℕ) : segmentValue D x j =
    1 + ((levels k).filter fun i ↦ cut k D.u D.σ i x ∧ j+1 ≤ i).card := by
  rw [segmentValue,ordinal_count]
  congr 2
  ext i
  simp only [positions,levels,mem_filter,mem_Icc,mem_range]
  by_cases hp : cut k D.u D.σ i x <;> simp [hp]
  omega

lemma val_segment (h : Loaded D s) (hc : Rows D 171 (cutValue D) s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    segmentTest.val s = segmentValue D x j := by
  rw [segmentTest,val_add,val_fixed,segment_eq,Nat.cast_add]
  congr 1
  apply val_levelCount h
  intro i hi z
  have hb := h.bound 173 (by decide) (by decide) i z
  have he' : (bindPair s 173 i z).real 172 = D.row x j := by rw [bind_other (by decide),he]
  have ht := (hc.bound 173 i z).read hb (val_otherLevel hb he' hj (i := i) (by simp)) hi
  rw [val_mul,ht,cutValue_eq,val_test,val_add,val_here hb he' hj,val_reg,bind_index,
    val_fixed,← Nat.cast_add,Nat.cast_le,flag_and]

theorem segments_spec (p : Ports k T) (h : Loaded D s) (hc : Rows D 171 (cutValue D) s) :
    Exec p (fill 172 .number segmentTest) s (fillCost 172 segmentTest k)
      (fun t ↦ Pass k 172 .number s t ∧ Rows D 172 (segmentValue D) t) := by
  refine fill_rows p h _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    rw [segment_eq]
    have ht := card_filter_le (levels k) (fun i ↦ cut k D.u D.σ i y ∧ l+1 ≤ i)
    rw [levels,card_range] at ht
    have hb := (scales_le D.space.positive).2.1
    unfold scaleLimit at hb
    have := linear_le D.space.positive
    unfold levels
    omega
  intro t ht hb _ y l hl he
  exact val_segment hb (hc.pass ht (by decide)) he hl

end OnlineMetricMatching.RunningTime.RAM.Geometry
