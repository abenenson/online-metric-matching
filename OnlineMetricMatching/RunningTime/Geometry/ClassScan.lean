module

public import OnlineMetricMatching.RunningTime.Geometry.BallCounts

/-!
# The last passing growth class

For each exponent, count nearby sites with sufficient growth. The last
successful exponent is the mathematical class by the greatest-power
characterization. The scan length depends only on the server bound.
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

variable {x : X} {j : ℕ}

def lastHit (r d : ℕ) (test result : Expr) (hr : r < 166 := by decide)
    (hd : 172 ≤ d := by decide) (hu : d+1 < 182 := by decide) :=
  scan r d (select test result (reg (d+1) (by omega))) hr hd hu

lemma val_lastHit {r d n l : ℕ} {hr hd hu} {test result : Expr} {z : ℝ}
    (hn : min (s.nat 9) (s.nat r) = n) (hl : l < n)
    (hit : ∀ b, test.val (bindPair s d l b) = 1 ∧ result.val (bindPair s d l b) = z)
    (miss : ∀ i, l < i → i < n → ∀ b, test.val (bindPair s d i b) = 0) :
    (lastHit r d test result hr hd hu).val s = z := by
  unfold lastHit
  refine scan_inv _ hn (fun i b ↦ l < i → b = z) (by simp) ?_ hl
  intro i hi b hb hil
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hil) with rfl | hlt
  · simp [select,(hit b).1,(hit b).2]
  have he := miss i hlt hi b
  simp [select,he]
  exact hb hlt

def candidates (D : Input k X S) (x : X) (j b : ℕ) :=
  (high j b).filter fun y ↦ dist x y ≤ R j * D.u / 256

lemma candidates_nonempty (D : Input k X S) (x : X) (j b : ℕ) :
    (candidates D x j b).Nonempty ↔ SegmentGuides.pass D.u j b x := by
  simp [candidates,SegmentGuides.pass,Tree.Plan.clamp_eq D.unit,Scales.near,
    Finset.filter_nonempty_iff]

def highTest := Expr.le (power (reg 173)) (getN 178 (pack (reg 175) (levelOf (reg 172))))
def nearTest := Expr.le (distance (siteOf (reg 172)) (reg 175)) (radiusAt * reg 10 / fixed 256)
def passes := Expr.le (fixed 1) (siteSum 175 (highTest * nearTest))

lemma val_passes (h : Loaded D s) (hr : Ranked D s) (hg : Rows D 178 growth s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) {b : ℕ} (hb : s.real 173 = b) :
    passes.val s = flag (SegmentGuides.pass D.u j b x) := by
  rw [passes,val_test,val_fixed,Nat.cast_one,← candidates_nonempty D x j b]
  suffices (siteSum 175 (highTest * nearTest)).val s = (candidates D x j b).card by
    rw [this,flag_pos]
  apply val_siteCount h hr
  intro y z
  have ht := h.bound 175 (by decide) (by decide) (D.rank y) z
  have he' : (bindPair s 175 (D.rank y) z).real 172 = D.row x j := by
    rw [bind_other (by decide),he]
  have hp := val_pack ht (a := reg 175) (x := y) (by simp)
    (val_levelOf (a := reg 172) ht he' hj)
  have hd := site_distance ht (val_siteOf (a := reg 172) ht he' hj)
    (b := reg 175) (y := y) (by simp)
  have hb' : (bindPair s 175 (D.rank y) z).real 173 = b := by
    rw [bind_other (by decide),hb]
  rw [val_mul,highTest,nearTest,val_test,val_test,
    val_power (s := bindPair s 175 (D.rank y) z) (a := reg 173) hb',(hg.bound 175 _ z).read ht hp hj,growth_eq,hd,
    val_div,val_mul,val_radiusAt ht he' hj,val_reg,ht.threshold,val_fixed,flag_and]
  apply congrArg flag
  apply propext
  rw [candidates,Finset.mem_filter,high,Finset.mem_filter]
  simp [R]

def classOf (D : Input k X S) (x : X) (j : ℕ) := SegmentGuides.index k D.u j x
def classScan := lastHit 9 173 passes (reg 173)

lemma class_small (D : Input k X S) (x : X) (j : ℕ) : classOf D x j < stride k := by
  have hu := index_le D.space D.u j x
  have hb := (scales_le D.space.positive).2.2.1
  unfold q at hu
  unfold scaleLimit at hb
  unfold classOf
  have := linear_le D.space.positive
  omega

lemma val_classScan (h : Loaded D s) (hr : Ranked D s) (hg : Rows D 178 growth s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    classScan.val s = classOf D x j := by
  have hp (i : ℕ) (z : ℝ) : passes.val (bindPair s 173 i z) =
      flag (SegmentGuides.pass D.u j i x) :=
    val_passes (h.bound 173 (by decide) (by decide) i z) (hr.bound _ _ _) (hg.bound _ _ _)
      (by rw [bind_other (by decide),he]) hj (by simp)
  refine val_lastHit (by rw [min_self,h.width]) (class_small D x j) ?_ ?_
  · intro z
    have hs : SegmentGuides.pass D.u j (classOf D x j) x :=
      (Finset.mem_filter.mp (index_mem k D.u j x)).2
    simp [hp,flag,hs]
  intro i hi _ z
  have hf : ¬ SegmentGuides.pass D.u j i x := by
    intro e
    have ht := (a_greatest D.space D.u j x).2 (show (2:ℝ)^i ∈ _ from ⟨i,e,rfl⟩)
    exact hi.not_ge ((pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp ht)
  simp [hp,flag,hf]

theorem classes_spec (p : Ports k T) (h : Loaded D s) (hr : Ranked D s)
    (hg : Rows D 178 growth s) :
    Exec p (fill 170 .number classScan) s (fillCost 170 classScan k)
      (fun t ↦ Pass k 170 .number s t ∧ Rows D 170 (classOf D) t) := by
  refine fill_rows p h _ (by decide) _ (by decide) _ (fun y l _ ↦ (class_small D y l).le) ?_
  intro t ht hb _ y l hl he
  exact val_classScan hb (hr.pass ht (by decide)) (hg.pass ht (by decide)) he hl

end OnlineMetricMatching.RunningTime.RAM.Geometry
