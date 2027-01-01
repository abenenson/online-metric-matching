module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowData
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sample parameters by bounded searches

The natural bank holds the integer K. Searching for the first power of four
covering its cube gives the depth without a real logarithm. The level and bin
powers themselves use the real bank.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Expr

variable {Γ : Scope} {u : Input} {m : Mem} {v : Γ.Val} {s b : ℕ}

/-- Rounding up before the binary search preserves the first covering power. -/
theorem bits_eq_clog {x : ℝ} (hx : 1 ≤ x) : bits x = (Nat.clog 2 ⌈x⌉₊ : ℝ) := by
  have h := Real.ceil_logb_natCast (b := 2) (zero_le_one.trans hx)
  rw [Int.clog_of_one_le_right _ hx, Real.logb, Nat.cast_ofNat] at h
  rw [bits, h, Int.cast_natCast]

theorem bits_nat (n : ℕ) : bits n = (Nat.clog 2 n : ℝ) := by
  have h := Real.ceil_logb_natCast (b := 2) (Nat.cast_nonneg (α := ℝ) n)
  rw [Int.clog_natCast, Real.logb, Nat.cast_ofNat] at h
  rw [bits, h, Int.cast_natCast]

def sizeK : Expr Γ ℕ := (lit 10).add (ceilLog 2 k)
def sampleK : Expr Γ ℝ := sizeK.cast
def sampleL : Expr Γ ℕ := (ceilLog 2 sizeK).succ
def depth : Expr Γ ℕ := ceilLog 4 (sizeK ^ 3)
def binCount : Expr Γ ℕ := (ceilLog 2 ((lit 16).mul (k ^ 12))).succ
def last : Expr Γ ℕ := ceilLog 2 (k ^ 3)

def level (i : Expr Γ ℕ) : Expr Γ ℝ := (lit 4).cast.powR i
def lo (j : Expr Γ ℕ) : Expr Γ ℝ := (lit 2).cast.powR j

def beta : Expr Γ ℝ := (lit 1).cast / (sampleL.cast ^ 5)
def delta : Expr Γ ℝ := (lit 1).cast / ((lit 4).cast * (depth.cast + (lit 2).cast))
def rho : Expr Γ ℝ := (lit 1).cast - (lit 1).cast / ((lit 100).cast * sampleL.cast)

theorem sampleK_eval : (sampleK (Γ := Γ)).eval u m v = SampleTree.K u.k := by
  rw [SampleTree.K, bits_nat]
  change ((10 + Nat.clog 2 u.k : ℕ) : ℝ) = _
  simp

theorem sampleL_eval : (sampleL (Γ := Γ)).eval u m v = SampleTree.L u.k := by
  rw [SampleTree.L, ← sampleK_eval (m := m) (v := v)]
  have h := Real.natCeil_logb_natCast 2 (sizeK.eval u m v)
  rw [Real.logb, Nat.cast_ofNat] at h
  change Nat.clog 2 (sizeK.eval u m v) + 1 =
    1 + ⌈Real.log (sizeK.eval u m v) / Real.log 2⌉₊
  rw [h, add_comm]

theorem depth_eval : (depth (Γ := Γ)).eval u m v = SampleTree.depth u.k := by
  rw [SampleTree.depth, ← sampleK_eval (m := m) (v := v)]
  have h := Real.natCeil_logb_natCast 4 (sizeK.eval u m v ^ 3)
  rw [Real.logb, Nat.cast_ofNat, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem binCount_eval :
    (binCount (Γ := Γ)).eval u m v = (SampleTree.exponents u.k).card := by
  rw [SampleTree.exponents, Finset.card_range]
  rfl

theorem last_eval : (last (Γ := Γ)).eval u m v = SampleRow.last u.k := rfl

theorem level_eval (i : Expr Γ ℕ) : (level i).eval u m v = (4 : ℝ) ^ i.eval u m v := by
  change ((4 : ℕ) : ℝ) ^ _ = _
  rw [Nat.cast_ofNat]

theorem lo_eval (j : Expr Γ ℕ) : (lo j).eval u m v = OfferBudget.dyad (j.eval u m v) := by
  change ((2 : ℕ) : ℝ) ^ _ = _
  rw [Nat.cast_ofNat, OfferBudget.dyad]

theorem beta_eval :
    (beta (Γ := Γ)).eval u m v = 1 / (SampleTree.L u.k : ℝ) ^ 5 := by
  change ((1 : ℕ) : ℝ) / (sampleL.eval u m v : ℝ) ^ 5 = _
  rw [Nat.cast_one, sampleL_eval]

theorem delta_eval :
    (delta (Γ := Γ)).eval u m v = 1 / (4 * ((SampleTree.depth u.k : ℝ) + 2)) := by
  change ((1 : ℕ) : ℝ) / ((↑(4 : ℕ) : ℝ) * (↑(depth.eval u m v) + ↑(2 : ℕ))) = _
  simp [depth_eval]

theorem rho_eval :
    (rho (Γ := Γ)).eval u m v = 1 - 1 / (100 * (SampleTree.L u.k : ℝ)) := by
  change ((1 : ℕ) : ℝ) - ↑(1 : ℕ) / ((↑(100 : ℕ) : ℝ) * ↑(sampleL.eval u m v)) = _
  simp [sampleL_eval]

/-- Includes the level searches, the largest literal, the two cube searches
and a spare increment for inclusive endpoints. -/
def budgetBound (n : ℕ) :=
  512 + scaleBudget n + (10 + n) + (10 + n)^3 + 16 * (n+1)^12 + 2

theorem budget_const (h : budgetBound u.k ≤ b) : 512 ≤ b := by
  unfold budgetBound at h
  omega

theorem budget_size (h : budgetBound u.k ≤ b) : u.k ≤ b := by
  unfold budgetBound at h
  omega

theorem budget_scale (n : ℕ) : scaleBudget n + 1 ≤ budgetBound n := by
  unfold budgetBound
  omega

private theorem clog_small {d : ℕ} (hd : 1 < d) (n : ℕ) : Nat.clog d n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self hd).le

private theorem sizeK_le : sizeK.eval u m v ≤ 10 + u.k :=
  Nat.add_le_add_left (clog_small (by decide : 1 < 2) u.k) 10

theorem sampleL_le : sampleL.eval u m v ≤ budgetBound u.k := by
  have h := (clog_small (by decide : 1 < 2) _).trans (sizeK_le (m := m) (v := v) (u := u))
  change Nat.clog 2 (sizeK.eval u m v) + 1 ≤ _
  unfold budgetBound
  omega

theorem depth_le : depth.eval u m v ≤ budgetBound u.k := by
  refine (clog_small (by decide : 1 < 4) _).trans
    ((Nat.pow_le_pow_left (sizeK_le (m := m) (v := v) (u := u)) 3).trans ?_)
  unfold budgetBound
  omega

theorem binCount_le : binCount.eval u m v ≤ budgetBound u.k := by
  have h := (clog_small (by decide : 1 < 2) _).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show u.k ≤ u.k+1 by omega) 12))
  change Nat.clog 2 (16 * u.k^12) + 1 ≤ _
  unfold budgetBound
  omega

theorem last_le : last.eval u m v + 1 ≤ budgetBound u.k := by
  have h := (clog_small (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_left (Nat.le_add_left u.k 10) 3)
  change Nat.clog 2 (u.k^3) + 1 ≤ _
  unfold budgetBound
  omega

private theorem sizeK_ok (h : budgetBound u.k ≤ b) : sizeK.ok u m v s b := by
  have hc := budget_const h
  exact ⟨show 10 ≤ b by omega, ceilLog_ok 2 k trivial (budget_size h) (by decide) (by omega),
    (clog_small (by decide : 1 < 2) _).trans (budget_size h)⟩

theorem sampleK_ok (h : budgetBound u.k ≤ b) : sampleK.ok u m v s b :=
  ⟨sizeK_ok h, trivial⟩

theorem sampleL_ok (h : budgetBound u.k ≤ b) : sampleL.ok u m v s b := by
  unfold budgetBound at h
  exact ⟨ceilLog_ok 2 sizeK (sizeK_ok h) (sizeK_le.trans (by omega)) (by decide) (by omega),
    trivial⟩

private theorem pow_ok (x : Expr Γ ℕ) (d r : ℕ) (hx : x.ok u m v s b)
    (hr : 1 ≤ r) (xr : x.eval u m v ≤ r) (rb : r ≤ b) (db : d ≤ b) (p : r^d ≤ b) :
    (x ^ d).ok u m v s b :=
  ⟨hr.trans rb, hx, db, db, xr.trans rb, fun _ hj ↦
    (Nat.pow_le_pow_left xr _).trans ((Nat.pow_le_pow_right hr hj.le).trans p)⟩

theorem depth_ok (h : budgetBound u.k ≤ b) : depth.ok u m v s b := by
  unfold budgetBound at h
  have p : (10+u.k)^3 ≤ b := by omega
  exact ceilLog_ok 4 (sizeK ^ 3)
    (pow_ok sizeK 3 (10+u.k) (sizeK_ok h) (by omega) sizeK_le (by omega) (by omega) p)
    ((Nat.pow_le_pow_left sizeK_le 3).trans p) (by decide) (by omega)

theorem binCount_ok (h : budgetBound u.k ≤ b) : binCount.ok u m v s b := by
  unfold budgetBound at h
  have p : 16 * (u.k+1)^12 ≤ b := by omega
  have t := Nat.pow_le_pow_left (show u.k ≤ u.k+1 by omega) 12
  have c : 16 ≤ b := by omega
  exact ⟨ceilLog_ok 2 ((lit 16).mul (k ^ 12))
    ⟨c, pow_ok k 12 (u.k+1) trivial (by omega) (Nat.le_succ _) (by omega) (by omega)
      (by omega), c, t.trans (by omega)⟩
    ((Nat.mul_le_mul_left 16 t).trans p) (by decide) (by omega), trivial⟩

theorem last_ok (h : budgetBound u.k ≤ b) : last.ok u m v s b := by
  unfold budgetBound at h
  have p : (10+u.k)^3 ≤ b := by omega
  have t := Nat.le_add_left u.k 10
  exact ceilLog_ok 2 (k ^ 3)
    (pow_ok k 3 (10+u.k) trivial (by omega) t (by omega) (by omega) p)
    ((Nat.pow_le_pow_left t 3).trans p) (by decide) (by omega)

theorem level_ok (i : Expr Γ ℕ) (h : budgetBound u.k ≤ b) (hi : i.ok u m v s b)
    (len : i.eval u m v ≤ b) : (level i).ok u m v s b := by
  have := budget_const h
  exact ⟨by omega, ⟨show 4 ≤ b by omega, trivial⟩, hi, len⟩

theorem lo_ok (j : Expr Γ ℕ) (h : budgetBound u.k ≤ b) (hj : j.ok u m v s b)
    (len : j.eval u m v ≤ b) : (lo j).ok u m v s b := by
  have := budget_const h
  exact ⟨by omega, ⟨show 2 ≤ b by omega, trivial⟩, hj, len⟩

private theorem L_pos : 0 < (sampleL.eval u m v : ℝ) := by
  rw [sampleL_eval, SampleTree.L]
  positivity

theorem beta_ok (h : budgetBound u.k ≤ b) : beta.ok u m v s b := by
  have := budget_const h
  have one : 1 ≤ b := by omega
  have five : 5 ≤ b := by omega
  exact ⟨⟨one, trivial⟩, ⟨one, ⟨sampleL_ok h, trivial⟩, five, five⟩,
    fun _ ↦ (pow_pos (L_pos (u := u) (m := m) (v := v)) 5).ne'⟩

theorem delta_ok (h : budgetBound u.k ≤ b) : delta.ok u m v s b := by
  have := budget_const h
  refine ⟨⟨show 1 ≤ b by omega, trivial⟩,
    ⟨⟨show 4 ≤ b by omega, trivial⟩, ⟨⟨depth_ok h, trivial⟩, ⟨show 2 ≤ b by omega, trivial⟩,
      by intro e; cases e⟩, by intro e; cases e⟩, fun _ ↦ ?_⟩
  change (↑(4 : ℕ) : ℝ) * (↑(depth.eval u m v) + ↑(2 : ℕ)) ≠ 0
  positivity

theorem rho_ok (h : budgetBound u.k ≤ b) : rho.ok u m v s b := by
  have := budget_const h
  have one : 1 ≤ b := by omega
  refine ⟨⟨one, trivial⟩, ⟨⟨one, trivial⟩, ⟨⟨show 100 ≤ b by omega, trivial⟩,
    ⟨sampleL_ok h, trivial⟩, by intro e; cases e⟩, fun _ ↦ ?_⟩, by intro e; cases e⟩
  exact mul_ne_zero (show (↑(100 : ℕ) : ℝ) ≠ 0 by norm_num)
    (L_pos (u := u) (m := m) (v := v)).ne'

end OnlineMetricMatching.PathAllocation.LocalArrays.Expr
