module

public import OnlineMetricMatching.RunningTime.Geometry.Palette

/-!
# Reading earlier decisions during the greedy pass

A test against the first-label order masks every unfilled row. The
remaining marks supply precisely the centers in the group already
processed. A second filter can ask for a particular color.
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

variable {x y : X} {j : ℕ}

def groupCode (row : Expr) := fixed 2 * getN 170 row + getN 171 row

structure Groups (D : Input k X S) (s : State) extends Loaded D s where
  ranked : Ranked D s
  classIndex : Rows D 170 (classOf D) s
  cutBit : Rows D 171 (cutValue D) s

lemma Groups.bound (h : Groups D s) (d : ℕ) (hd : 172 ≤ d) (hu : d+1 < 200)
    (i : ℕ) (z : ℝ) : Groups D (bindPair s d i z) :=
  ⟨h.toLoaded.bound d hd hu i z,h.ranked.bound _ _ _,h.classIndex.bound _ _ _,
    h.cutBit.bound _ _ _⟩

lemma Groups.pass (h : Groups D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t)
    (hr : 171 < r) : Groups D t :=
  ⟨h.toLoaded.pass hp (by omega),h.ranked.pass hp (by omega),
    h.classIndex.pass hp (by omega),h.cutBit.pass hp (by omega)⟩

lemma val_groupCode (h : Groups D s) {a : Expr} (he : a.val s = D.row x j) (hj : j ≤ L k) :
    (groupCode a).val s = keyCode (D.key x j) := by
  rw [groupCode,val_add,val_mul,val_fixed,h.classIndex.read h.toLoaded he hj,
    h.cutBit.read h.toLoaded he hj,keyCode,Nat.cast_add,Nat.cast_mul]
  rfl

def decision (D : Input k X S) (x : X) (j : ℕ) := mark D j x

def Earlier (D : Input k X S) (x : X) (j : ℕ) (s : State) :=
  ∀ y, D.rank y < D.rank x → s.nat (addr k 177 (D.row y j)) = mark D j y

lemma Earlier.bound (h : Earlier D x j s) (d i : ℕ) (z : ℝ) :
    Earlier D x j (bindPair s d i z) := fun _ ↦ h _

lemma earlier_of_filled
    (hf : Filled k 177 (fun l n _ ↦ RowTest D (decision D) l n) (D.row x j) s)
    (hj : j ≤ L k) : Earlier D x j s := by
  intro y hy
  have he : D.row y j < D.row x j :=
    (packed_lt hy (Nat.lt_succ_of_le hj)).trans_le (Nat.le_add_right _ j)
  exact hf _ he y j hj rfl

def candidateRow := pack (reg 175) here
def priorMark := Expr.le (reg 175 + fixed 1) (siteOf (reg 172)) * getN 177 candidateRow

lemma val_candidateRow (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hy : s.real 175 = D.rank y) : candidateRow.val s = D.row y j :=
  val_pack h (a := reg 175) hy (val_here h he hj)

lemma val_priorMark (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) (hy : s.real 175 = D.rank y) :
    priorMark.val s = previous D j x y := by
  rw [priorMark,val_mul,val_test,val_add,val_fixed,val_reg,hy,
    val_siteOf (a := reg 172) h he hj,← Nat.cast_add,Nat.cast_le]
  by_cases hl : D.rank y < D.rank x
  · rw [val_getN h.toSetup _ (val_candidateRow h he hj hy) (D.row_small y hj).le,hp y hl]
    simp [previous,flag,hl]
  simp [previous,flag,hl]

def matchGroup := equals (groupCode candidateRow) (groupCode (reg 172))
def gap := distance (siteOf (reg 172)) (reg 175)
def inRange (radius : Expr) :=
  matchGroup * (Expr.le gap radius * Expr.le (fixed 1) priorMark)

lemma val_matchGroup (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hy : s.real 175 = D.rank y) : matchGroup.val s = flag (D.key y j = D.key x j) := by
  rw [matchGroup,val_equals,val_groupCode h (val_candidateRow h.toLoaded he hj hy) hj,
    val_groupCode (a := reg 172) h he hj,Nat.cast_inj,keyCode_injective.eq_iff]

lemma val_gap (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hy : s.real 175 = D.rank y) : gap.val s = dist x y :=
  site_distance h (val_siteOf (a := reg 172) h he hj) (b := reg 175) hy

lemma val_inRange (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) (hy : s.real 175 = D.rank y) (radius : Expr) :
    (inRange radius).val s = flag (y ∈ prior D j x (radius.val s)) := by
  rw [inRange,val_mul,val_mul,val_matchGroup h he hj hy,val_test,val_test,
    val_gap h.toLoaded he hj hy,val_priorMark h.toLoaded he hj hp hy,val_fixed,
    Nat.cast_le,flag_and,flag_and,prior,close,Finset.mem_filter,and_iff_right (Finset.mem_univ y)]
  rfl

def blockers := siteSum 175 (inRange (radiusAt / fixed 8))

lemma val_blockers (h : Groups D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    (hp : Earlier D x j s) : blockers.val s = (prior D j x (R j / 8)).card := by
  apply val_siteCount h.toLoaded h.ranked
  intro y z
  have hb := h.bound 175 (by decide) (by decide) (D.rank y) z
  have he' : (bindPair s 175 (D.rank y) z).real 172 = D.row x j := by
    rw [bind_other (by decide),he]
  rw [val_inRange hb he' hj (hp.bound _ _ _) (y := y) (by simp),val_div,
    val_radiusAt hb.toLoaded he' hj,val_fixed]
  norm_num

end OnlineMetricMatching.RunningTime.RAM.Geometry
