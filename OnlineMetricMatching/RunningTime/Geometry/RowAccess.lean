module

public import OnlineMetricMatching.RunningTime.Geometry.CenterTables

/-!
# Decoding and reading site-level rows

Use a ceiling on the integer numerator plus one to recover a quotient.
It decodes a packed row even at an exact multiple of its width. The same
calculation gives the residue test for a cut.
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
variable (D : Input k X S) {s t : State}

def quotient (a b : Expr) := Expr.map Expr.ceil ((a + fixed 1) / b) - fixed 1
def residue (a b : Expr) := a - quotient a b * b

variable {D}

lemma val_quotient_pack {a b : Expr} {i j n : ℕ} (h : Setup k s)
    (ha : a.val s = ↑(i*n+j)) (hb : b.val s = n) (hj : j < n) (hi : i < stride k) :
    (quotient a b).val s = i := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : ⌈((↑(i*n+j) : ℝ)+1) / (n:ℝ)⌉₊ = i+1 := by
    rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,lt_div_iff₀ hn,div_le_iff₀ hn]
    push_cast
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [quotient,val_sub,val_fixed,val_ceil h _ (x := ((↑(i*n+j) : ℝ)+1)/n)
    (by simp only [val_div,val_add,ha,hb,val_fixed,Nat.cast_one]) (hc ▸ hi),hc]
  simp

lemma val_quotient {a b : Expr} {i n : ℕ} (h : Setup k s)
    (ha : a.val s = i) (hb : b.val s = n) (hn : 0 < n) (hi : i < stride k) :
    (quotient a b).val s = ↑(i/n) := by
  exact val_quotient_pack h (j := i%n)
    (by rw [Nat.div_add_mod' i n,ha]) hb (Nat.mod_lt _ hn) ((Nat.div_le_self _ _).trans_lt hi)

lemma val_residue {a b : Expr} {i n : ℕ} (h : Setup k s)
    (ha : a.val s = i) (hb : b.val s = n) (hn : 0 < n) (hi : i < stride k) :
    (residue a b).val s = ↑(i%n) := by
  rw [residue,val_sub,val_mul,val_quotient h ha hb hn hi,ha,hb,sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div' i n).symm

def siteOf (a : Expr) := quotient a (nat 165)
def levelOf (a : Expr) := residue a (nat 165)
def pack (a b : Expr) := a * nat 165 + b

variable {x : X} {j : ℕ}

lemma val_siteOf {a : Expr} (h : Loaded D s) (he : a.val s = D.row x j) (hj : j ≤ L k) :
    (siteOf a).val s = D.rank x :=
  val_quotient_pack h.toSetup he (by simp [h.w_eq]) (Nat.lt_succ_of_le hj)
    ((D.rank_lt x).trans_le D.copies)

lemma val_levelOf {a : Expr} (h : Loaded D s) (he : a.val s = D.row x j) (hj : j ≤ L k) :
    (levelOf a).val s = j := by
  change (a - siteOf a * nat 165).val s = _
  rw [val_sub,val_mul,val_siteOf h he hj,he,val_nat,h.w_eq,Input.row]
  simp

lemma val_pack {a b : Expr} (h : Loaded D s) (ha : a.val s = D.rank x) (hb : b.val s = j) :
    (pack a b).val s = D.row x j := by simp [pack,ha,hb,h.w_eq,Input.row]

lemma site_distance {a b : Expr} {y : X} (h : Loaded D s)
    (ha : a.val s = D.rank x) (hb : b.val s = D.rank y) :
    (distance a b).val s = dist x y := by
  obtain ⟨i,rfl,hi⟩ := D.rank_spec x
  obtain ⟨l,rfl,hl⟩ := D.rank_spec y
  exact val_distance h (ha.trans (congrArg Nat.cast hi.symm))
    (hb.trans (congrArg Nat.cast hl.symm))

def Rows (D : Input k X S) (r : ℕ) (F : X → ℕ → ℕ) (s : State) :=
  ∀ x j, j ≤ L k → s.nat (addr k r (D.row x j)) = F x j

variable {r : ℕ} {F : X → ℕ → ℕ}

lemma Rows.bound (h : Rows D r F s) (d i : ℕ) (z : ℝ) : Rows D r F (bindPair s d i z) :=
  fun y l ↦ h y l

lemma Rows.pass (h : Rows D r F s) {b : ℕ} {w : Kind} (hp : Pass k b w s t) (hr : b ≠ r) :
    Rows D r F t := by
  intro y l hl
  exact (hp.nat _ (.inr (le_trans (by decide) (addr_large _ _ _)))
    (.inr (outside_slot hr.symm (D.row_small y hl)))).trans (h y l hl)

lemma Rows.read {a : Expr} (hr : Rows D r F s) (h : Loaded D s)
    (he : a.val s = D.row x j) (hj : j ≤ L k) :
    (getN r a).val s = F x j := by
  rw [val_getN h.toSetup r he (D.row_small x hj).le,hr x j hj]

def RowTest (D : Input k X S) (F : X → ℕ → ℕ) (i n : ℕ) :=
  ∀ x j, j ≤ L k → i = D.row x j → n = F x j

theorem fill_rows (p : Ports k T) (h : Loaded D s) (r : ℕ) (hr : r ≠ 0)
    (a : Expr) (ha : 182 + a.size < 200) (F : X → ℕ → ℕ)
    (small : ∀ x j, j ≤ L k → F x j ≤ stride k)
    (body : ∀ t, Pass k r .number s t → Loaded D t →
      Filled k r (fun l n _ ↦ RowTest D F l n) (min (stride k) ⌈t.real 172⌉₊) t →
      ∀ x j, j ≤ L k → t.real 172 = D.row x j → a.val t = F x j) :
    Exec p (fill r .number a) s (fillCost r a k)
      (fun t ↦ Pass k r .number s t ∧ Rows D r F t) := by
  have step : ∀ i < stride k, ∀ t, Pass k r .number s t →
      Filled k r (fun l n _ ↦ RowTest D F l n) i t → t.real 172 = i →
      RowTest D F i (min (stride k) ⌈a.val t⌉₊) := by
    rintro _ hi t ht hf he y l hl rfl
    exact clip_eq (body t ht (h.pass ht hr) (by rw [clip_eq he hi.le]; exact hf)
      y l hl he) (small y l hl)
  refine (fill_number p s h.toSetup r a ha (RowTest D F) step).post ?_
  rintro t ⟨ht,hf⟩
  exact ⟨ht,fun y l hl ↦ hf _ (D.row_small y hl) y l hl rfl⟩

end OnlineMetricMatching.RunningTime.RAM.Geometry
