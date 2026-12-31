module

public import OnlineMetricMatching.RunningTime.Geometry.TablePass

/-!
# Evaluation rules for geometry formulas

These rules reduce table lookups, tests and bounded scans to operations
on the mathematical entries. A scan invariant can depend on the entire
prefix already inspected, including the empty prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr
variable {s : State}

@[simp] lemma val_fixed (a : ℕ) : (fixed a).val s = a := rfl
@[simp] lemma val_nat (a : ℕ) (h) : (nat a h).val s = s.nat a := rfl
@[simp] lemma val_reg (a : ℕ) (h) : (reg a h).val s = s.real a := rfl
@[simp] lemma val_add (x y : Expr) : (x + y).val s = x.val s + y.val s := rfl
@[simp] lemma val_sub (x y : Expr) : (x - y).val s = x.val s - y.val s := rfl
@[simp] lemma val_mul (x y : Expr) : (x * y).val s = x.val s * y.val s := rfl
@[simp] lemma val_div (x y : Expr) : (x / y).val s = x.val s / y.val s := rfl
@[simp] lemma val_le (x y : Expr) :
    (Expr.le x y).val s = if x.val s ≤ y.val s then 1 else 0 := rfl

def select (test a b : Expr) := test * a + (fixed 1 - test) * b

lemma val_select (test a b : Expr) (P : Prop) [Decidable P]
    (h : test.val s = if P then 1 else 0) :
    (select test a b).val s = if P then a.val s else b.val s := by
  by_cases hp : P <;> simp [select,h,hp]

def getN (q : ℕ) (a : Expr) := Expr.map (fetchN q) a
def getR (q : ℕ) (a : Expr) := Expr.map (fetchR q) a

lemma val_getN (h : Setup k s) (q : ℕ) {a : Expr} {i : ℕ}
    (ha : a.val s = i) (hi : i ≤ stride k) :
    (getN q a).val s = s.nat (addr k q i) := by
  change (s.nat (cell s q (a.val s)) : ℝ) = _
  rw [ha, cell_addr h q hi]

lemma val_getR (h : Setup k s) (q : ℕ) {a : Expr} {i : ℕ}
    (ha : a.val s = i) (hi : i ≤ stride k) :
    (getR q a).val s = s.real (addr k q i) := by
  change s.real (cell s q (a.val s)) = _
  rw [ha, cell_addr h q hi]

lemma val_ceil (h : Setup k s) (a : Expr) {x : ℝ} (ha : a.val s = x)
    (hx : ⌈x⌉₊ ≤ stride k) : (Expr.map Expr.ceil a).val s = (⌈x⌉₊ : ℝ) := by
  change (clip s (a.val s) : ℝ) = _
  rw [clip,ha,h.width,min_eq_right hx]

def power (a : Expr) := Expr.map expo (a * Expr.map ln (fixed 2))

lemma val_power {a : Expr} {i : ℕ} (ha : a.val s = i) :
    (power a).val s = SegmentGuides.R i := by
  change exp (a.val s * (if (0:ℝ) < (2:ℕ) then log (2:ℕ) else 0)) = _
  rw [ha,ite_eq_left (by norm_num),exp_nat_mul,exp_log (by norm_num)]
  simp [SegmentGuides.R]

@[simp] lemma bind_nat (d i : ℕ) (x : ℝ) : (bindPair s d i x).nat = s.nat := rfl

@[simp] lemma bind_index (d i : ℕ) (x : ℝ) : (bindPair s d i x).real d = i := by
  simp [bindPair,State.putR]

@[simp] lemma bind_acc (d i : ℕ) (x : ℝ) : (bindPair s d i x).real (d+1) = x := by
  simp [bindPair,State.putR]

lemma bind_other {d l : ℕ} (h : l < d ∨ d+1 < l) (i : ℕ) (x : ℝ) :
    (bindPair s d i x).real l = s.real l := by
  simp [bindPair,State.putR,update_of_ne (show l ≠ d+1 by omega),
    update_of_ne (show l ≠ d by omega)]

lemma scan_inv {r d n : ℕ} {hr hd hu} (a : Expr)
    (hn : min (s.nat 9) (s.nat r) = n) (I : ℕ → ℝ → Prop) (init : I 0 0)
    (step : ∀ i < n, ∀ x, I i x → I (i+1) (a.val (bindPair s d i x))) :
    I n ((scan r d a hr hd hu).val s) := by
  change I n (foldVal s d a (min (s.nat 9) (s.nat r)))
  rw [hn]
  suffices ∀ j ≤ n, I j (foldVal s d a j) from this n le_rfl
  intro j
  induction j with
  | zero => exact fun _ ↦ init
  | succ j ih => exact fun hj ↦ step j hj _ (ih (by omega))

lemma scan_sum {r d n : ℕ} {hr hd hu} (a : Expr)
    (hn : min (s.nat 9) (s.nat r) = n) (F : ℕ → ℝ)
    (step : ∀ i < n, ∀ x, a.val (bindPair s d i x) = x + F i) :
    (scan r d a hr hd hu).val s = ∑ i ∈ Finset.range n, F i := by
  refine scan_inv a hn (fun j x ↦ x = ∑ i ∈ Finset.range j, F i) (by simp) ?_
  intro i hi x hx
  rw [step i hi, hx, Finset.sum_range_succ]

lemma fill_number (p : Ports k T) (s : State) (hs : Setup k s) (q : ℕ)
    (a : Expr) (ha : 182 + a.size < 200) (P : ℕ → ℕ → Prop)
    (body : ∀ i < stride k, ∀ t, Pass k q .number s t →
      Filled k q (fun l n _ ↦ P l n) i t → t.real 172 = i →
      P i (min (stride k) ⌈a.val t⌉₊)) :
    Exec p (fill q .number a) s (fillCost q a k)
      (fun t ↦ Pass k q .number s t ∧ Filled k q (fun l n _ ↦ P l n) (stride k) t) := by
  refine fill_spec p s hs q .number a ha (fun l n _ ↦ P l n) ?_
  intro i hi t ht hf he u hu
  rw [show u.nat (addr k q i) = _ from hu]
  exact body i hi t ht hf he

lemma clip_eq {x : ℝ} {n : ℕ} (h : x = n) (hn : n ≤ stride k) :
    min (stride k) ⌈x⌉₊ = n := by rw [h,Nat.ceil_natCast,min_eq_right hn]

end OnlineMetricMatching.RunningTime.RAM.Geometry
