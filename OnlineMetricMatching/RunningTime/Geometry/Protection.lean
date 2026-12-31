module

public import OnlineMetricMatching.RunningTime.Geometry.ClassScan

/-!
# Identifying the free cut positions

A level protects an interval determined by its growth class. Test both
ends using integer comparisons, then count protecting levels. Position
zero is always excluded from the list of SegmentGuides.free positions.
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

def levelCount (test : Expr) := scan 165 173 (reg 174 + test)

lemma val_levelCount (h : Loaded D s) (test : Expr) (P : ℕ → Prop)
    [DecidablePred P]
    (step : ∀ i, i ≤ L k → ∀ z, test.val (bindPair s 173 i z) = flag (P i)) :
    (levelCount test).val s = ((levels k).filter P).card := by
  have hn : min (s.nat 9) (s.nat 165) = L k + 1 := by
    rw [h.width,h.w_eq,min_eq_right (D.bounds.2.trans (dim_le k))]
  unfold levelCount
  refine (scan_sum _ hn (fun i ↦ flag (P i)) ?_).trans ?_
  · intro i hi z
    rw [val_add,step _ (Nat.le_of_lt_succ hi),val_reg]
    exact congrArg (· + flag (P i)) (bind_acc 173 i z)
  have e := sum_filter (s := levels k) (p := P) (f := fun _ ↦ (1:ℝ))
  refine Eq.trans ?_ (Eq.trans e.symm (by simp))
  apply sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [flag,hi]

def otherLevel := pack (siteOf (reg 172)) (reg 173)
def here := levelOf (reg 172)
def twiceEll := fixed 2 * nat 162 / fixed 3
def protectionTest :=
  let b := getN 170 otherLevel
  Expr.le twiceEll b * (Expr.le (reg 173) (here + nat 162) *
    Expr.le (here + twiceEll) (reg 173 + b))

def protectsAt (D : Input k X S) (x : X) (j i : ℕ) :=
  m k ^ 2 ≤ a k D.u i x ∧ i ≤ j + q k ∧ j ≤ top k D.u i x

lemma protectsAt_iff (D : Input k X S) (x : X) (j i : ℕ) :
    protectsAt D x j i ↔ 2 * ell k ≤ classOf D x i ∧ i ≤ j + q k ∧
      j + 2 * ell k ≤ i + classOf D x i := by
  have hm : m k ^ 2 = (2:ℝ) ^ (2 * ell k) := by
    rw [m_pow,Nat.mul_comm, pow_mul]
  rw [protectsAt,hm,a,pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2),top,classOf]
  omega

lemma val_here (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    here.val s = j := val_levelOf (a := reg 172) h he hj

lemma val_otherLevel (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    {i : ℕ} (hi : s.real 173 = i) : otherLevel.val s = D.row x i :=
  val_pack h (val_siteOf (a := reg 172) h he hj) (b := reg 173) hi

lemma val_protection (h : Loaded D s) (hc : Rows D 170 (classOf D) s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k)
    {i : ℕ} (hi : i ≤ L k) (hi' : s.real 173 = i) :
    protectionTest.val s = flag (protectsAt D x j i) := by
  have ht : twiceEll.val s = ↑(2 * ell k) := by
    simp [twiceEll,h.q_eq,q]
    ring
  have hb := hc.read h (val_otherLevel h he hj hi') hi
  unfold protectionTest
  rw [val_mul,val_mul,val_test,val_test,val_test,ht,hb,val_add,val_add,val_add,
    val_reg,hi',val_here h he hj,ht,hb,val_nat,h.q_eq,flag_and,flag_and,protectsAt_iff]
  apply congrArg flag
  norm_cast

def freeBit (D : Input k X S) (x : X) (j : ℕ) := if j ∈ SegmentGuides.free k D.u x then 1 else (0:ℕ)
def freeTest := Expr.le (fixed 1) here * Expr.le (levelCount protectionTest) (fixed 0)

lemma flag_cast (P : Prop) [Decidable P] :
    flag P = ↑(if P then 1 else (0:ℕ)) := by by_cases hp : P <;> simp [flag,hp]

lemma val_free (h : Loaded D s) (hc : Rows D 170 (classOf D) s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    freeTest.val s = freeBit D x j := by
  have hn := val_levelCount h protectionTest (protectsAt D x j) (by
    intro i hi z
    exact val_protection (h.bound 173 (by decide) (by decide) i z) (hc.bound _ _ _)
      (by rw [bind_other (by decide),he]) hj hi (by simp))
  rw [freeTest,val_mul,val_test,val_test,val_fixed,val_fixed,val_here h he hj,hn,
    flag_and,freeBit,← flag_cast]
  apply congrArg flag
  apply propext
  have ha : ((levels k).filter (protectsAt D x j)).Nonempty ↔ protects k D.u j x := by
    rw [filter_nonempty_iff]
    rfl
  rw [SegmentGuides.free,mem_filter,positions,mem_Icc,← ha,← card_pos]
  simp [hj]

theorem free_spec (p : Ports k T) (h : Loaded D s) (hc : Rows D 170 (classOf D) s) :
    Exec p (fill 179 .number freeTest) s (fillCost 179 freeTest k)
      (fun t ↦ Pass k 179 .number s t ∧ Rows D 179 (freeBit D) t) := by
  refine fill_rows p h _ (by decide) _ (by decide) _ ?_ ?_
  · intro y l _
    have := linear_le D.space.positive
    unfold freeBit
    split <;> omega
  intro t ht hb _ y l hl he
  exact val_free hb (hc.pass ht (by decide)) he hl

end OnlineMetricMatching.RunningTime.RAM.Geometry
