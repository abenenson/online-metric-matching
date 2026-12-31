module

public import OnlineMetricMatching.RunningTime.Geometry.PaintScan

/-!
# Positions and palette sizes for the center lists

Count the selected sites with smaller first labels to compute each
center's position. Find the greatest used color by a bounded scan.
These two tables suffice to write every list in increasing rank order.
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
variable {x y : X} {j : ℕ}

structure Painted (D : Input k X S) (s : State) extends Groups D s where
  marks : Rows D 177 (decision D) s

lemma Painted.bound (h : Painted D s) (d : ℕ) (hd : 172 ≤ d) (hu : d+1 < 200)
    (i : ℕ) (z : ℝ) : Painted D (bindPair s d i z) :=
  ⟨h.toGroups.bound d hd hu i z,h.marks.bound _ _ _⟩

lemma Painted.pass (h : Painted D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t)
    (hr : 171 < r) (hn : r ≠ 177) : Painted D t :=
  ⟨h.toGroups.pass hp hr,h.marks.pass hp hn⟩

def memberRow (a : Expr) := pack (reg 175) (levelOf a)
def isCenter (a : Expr) := equals (groupCode (memberRow a)) (groupCode a) *
  Expr.le (fixed 1) (getN 177 (memberRow a))

lemma val_memberRow {a : Expr} (h : Loaded D s) (ha : a.val s = D.row x j) (hj : j ≤ L k)
    (hy : s.real 175 = D.rank y) : (memberRow a).val s = D.row y j :=
  val_pack h (a := reg 175) hy (val_levelOf h ha hj)

lemma val_isCenter {a : Expr} (h : Painted D s) (ha : a.val s = D.row x j) (hj : j ≤ L k)
    (hy : s.real 175 = D.rank y) :
    (isCenter a).val s = flag (y ∈ centers D j (D.key x j)) := by
  have he := val_memberRow h.toLoaded ha hj hy
  rw [isCenter,val_mul,val_equals,val_groupCode h.toGroups he hj,
    val_groupCode h.toGroups ha hj,Nat.cast_inj,keyCode_injective.eq_iff,
    val_test,h.marks.read h.toLoaded he hj,val_fixed,Nat.cast_le,flag_and,mem_centers]
  rfl

def listPosition (D : Input k X S) (x : X) (j : ℕ) := D.position (centers D j (D.key x j)) x
def beforeCount := siteSum 175 (isCenter (reg 172) *
  Expr.le (reg 175 + fixed 1) (siteOf (reg 172)))

lemma val_beforeCount (h : Painted D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    beforeCount.val s = listPosition D x j := by
  apply val_siteCount h.toLoaded h.ranked
  intro y z
  have hb := h.bound 175 (by decide) (by decide) (D.rank y) z
  have he' : (reg 172).val (bindPair s 175 (D.rank y) z) = D.row x j := by
    rw [val_reg,bind_other (by decide),he]
  rw [val_mul,val_isCenter hb he' hj (y := y) (by simp),val_test,val_add,val_reg,
    bind_index,val_fixed,val_siteOf hb.toLoaded he' hj,← Nat.cast_add,Nat.cast_le,
    flag_and,mem_filter]
  rfl

theorem positions_spec (p : Ports k T) (h : Painted D s) :
    Exec p (fill 180 .number beforeCount) s (fillCost 180 beforeCount k)
      (fun t ↦ Pass k 180 .number s t ∧ Rows D 180 (listPosition D) t) := by
  refine fill_rows p h.toLoaded _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    exact (card_le_univ _).trans (D.space.size.trans
      (by have := linear_le D.space.positive; omega))
  intro t ht _ _ y l hl he
  exact val_beforeCount (h.pass ht (by decide) (by decide)) he hl

def hasColor := Expr.le (fixed 1) (siteSum 175 (isCenter (reg 172) *
  equals (getN 177 candidateRow) (reg 173 + fixed 1)))
def paletteSize := lastHit 2 173 hasColor (reg 173) + fixed 1

lemma val_hasColor (h : Painted D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    {i : ℕ} (hi : s.real 173 = i) :
    hasColor.val s = flag (∃ y ∈ centers D j (D.key x j), paintOf D j y = i) := by
  let A := (centers D j (D.key x j)).filter fun y ↦ paintOf D j y = i
  rw [hasColor,val_test,val_fixed,Nat.cast_one,← filter_nonempty_iff]
  suffices (siteSum 175 (isCenter (reg 172) *
      equals (getN 177 candidateRow) (reg 173 + fixed 1))).val s = A.card by
    rw [this,flag_pos]
  apply val_siteCount h.toLoaded h.ranked
  intro y z
  have hb := h.bound 175 (by decide) (by decide) (D.rank y) z
  have he' : (bindPair s 175 (D.rank y) z).real 172 = D.row x j := by
    rw [bind_other (by decide),he]
  have hy : (bindPair s 175 (D.rank y) z).real 175 = D.rank y := by simp
  rw [val_mul,val_isCenter (a := reg 172) hb he' hj hy,val_equals,
    hb.marks.read hb.toLoaded (val_candidateRow hb.toLoaded he' hj hy) hj,val_add,
    val_reg,bind_other (by decide),hi,val_fixed,← Nat.cast_add,Nat.cast_inj,flag_and]
  apply congrArg flag
  apply propext
  unfold A
  rw [mem_filter]
  by_cases e : y ∈ centers D j (D.key x j)
  · have := ((mem_centers D).mp e).2
    simp only [e,true_and,paintOf,decision]
    omega
  simp [e]

def paletteValue (D : Input k X S) (x : X) (j : ℕ) := (nets D j (D.key x j)).count

lemma val_paletteSize (h : Painted D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    paletteSize.val s = paletteValue D x j := by
  let g := D.key x j
  have ht : paletteTop D j g < k := palette_le D j g
  have hv (i : ℕ) (z : ℝ) : hasColor.val (bindPair s 173 i z) =
      flag (∃ y ∈ centers D j g, paintOf D j y = i) :=
    val_hasColor (h.bound 173 (by decide) (by decide) i z)
      (by rw [bind_other (by decide),he]) hj (by simp)
  rw [paletteSize,val_add,val_fixed]
  change _ = (↑(paletteTop D j g + 1) : ℝ)
  rw [Nat.cast_add]
  congr 1
  refine val_lastHit h.toLoaded.k_count ht ?_ ?_
  · intro z
    obtain ⟨y,hy,he⟩ := exists_mem_eq_sup _ (group_nonempty D x j) (paintOf D j)
    have ha : ∃ y ∈ centers D j g, paintOf D j y = paletteTop D j g := ⟨y,hy,he.symm⟩
    simp [hv,flag,ha]
  intro i hi _ z
  have ha : ¬ ∃ y ∈ centers D j g, paintOf D j y = i := by
    rintro ⟨y,hy,rfl⟩
    exact hi.not_ge (painted_le D _ _ _ hy)
  simp [hv,flag,ha]

theorem palettes_spec (p : Ports k T) (h : Painted D s) :
    Exec p (fill 175 .number paletteSize) s (fillCost 175 paletteSize k)
      (fun t ↦ Pass k 175 .number s t ∧ Rows D 175 (paletteValue D) t) := by
  refine fill_rows p h.toLoaded _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    exact (palette_le D l (D.key y l)).trans (by have := linear_le D.space.positive; omega)
  intro t ht _ _ y l hl he
  exact val_paletteSize (h.pass ht (by decide) (by decide)) he hl

end OnlineMetricMatching.RunningTime.RAM.Geometry
