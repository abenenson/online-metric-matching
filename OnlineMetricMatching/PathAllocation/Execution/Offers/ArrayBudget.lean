module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudgetScales

/-!
# Offer arithmetic from local counts

The two populations and the raw name count come from the ball tables. Only
the population ratio needs a real ceiling. A raw count already belongs to
the natural bank. Table membership, the split test and the incoming edge
threshold are applied by the caller.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Expr

variable {Γ : Scope} {u : Input} {m : Mem} {v : Γ.Val} {s b : ℕ}

def bitsRatio (x y : Expr Γ ℕ) : Expr Γ ℝ :=
  (ceilLog 2 ((x.cast / y.cast).ceilUpTo k)).cast

theorem bitsRatio_eval (x y : Expr Γ ℕ)
    (hy : 1 ≤ y.eval u m v) (hyx : y.eval u m v ≤ x.eval u m v)
    (hx : x.eval u m v ≤ u.k) :
    (bitsRatio x y).eval u m v = bits ((x.eval u m v : ℝ) / y.eval u m v) := by
  have h1 : 1 ≤ (y.eval u m v : ℝ) := Nat.one_le_cast.mpr hy
  have low := (one_le_div (zero_lt_one.trans_le h1)).mpr (Nat.cast_le (α := ℝ) |>.mpr hyx)
  have high : (x.eval u m v : ℝ) / y.eval u m v ≤ u.k :=
    (div_le_self (Nat.cast_nonneg _) h1).trans (Nat.cast_le.mpr hx)
  change (Nat.clog 2 (((x.cast / y.cast).ceilUpTo k).eval u m v) : ℝ) = _
  rw [ceilUpTo_eval _ _ high, bits_eq_clog low]
  rfl

theorem bitsRatio_ok (x y : Expr Γ ℕ) (h : budgetBound u.k ≤ b)
    (hx : x.ok u m v s b) (hy : y.ok u m v s b) (pos : 1 ≤ y.eval u m v) :
    (bitsRatio x y).ok u m v s b := by
  have hn := budget_size h
  have hc := budget_const h
  have nz : (y.eval u m v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < y.eval u m v from pos)).ne'
  exact ⟨ceilLog_ok 2 ((x.cast / y.cast).ceilUpTo k)
    (ceilUpTo_ok _ _ ⟨⟨hx, trivial⟩, ⟨hy, trivial⟩, fun _ ↦ nz⟩ trivial hn)
    ((min_le_left u.k _).trans hn) (by decide) (by omega), trivial⟩

/-- The first branch includes equality at the cutoff. -/
def nearBudget (q a : Expr Γ ℝ) (outerPop innerPop rawCount : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE (q / (lit 256).cast) a ((lit 4).cast * sampleK * q)
    (q * ((lit 1).cast + bitsRatio outerPop innerPop + (ceilLog 2 rawCount).cast))

def farBudget (q : Expr Γ ℝ) (rawCount : Expr Γ ℕ) : Expr Γ ℝ :=
  q * (ceilLog 2 rawCount).cast

theorem farBudget_eval (q : Expr Γ ℝ) (c : Expr Γ ℕ) :
    (farBudget q c).eval u m v = q.eval u m v * bits (c.eval u m v) := by
  rw [bits_nat]
  rfl

theorem farBudget_ok (q : Expr Γ ℝ) (c : Expr Γ ℕ) (h : budgetBound u.k ≤ b)
    (hq : q.ok u m v s b) (hc : c.ok u m v s b) (len : c.eval u m v ≤ u.k) :
    (farBudget q c).ok u m v s b := by
  have := budget_const h
  exact ⟨hq, ⟨ceilLog_ok 2 c hc (len.trans (budget_size h)) (by decide) (by omega), trivial⟩,
    by intro e; cases e⟩

theorem nearBudget_eval {X C : Type} [Fintype X] [MetricSpace X]
    (raw : X → C) (x : X) (q a : Expr Γ ℝ) (outerPop innerPop c : Expr Γ ℕ)
    (size : Fintype.card X ≤ u.k) (hq : 0 < q.eval u m v)
    (ho : (outerPop.eval u m v : ℝ) = pop x (512 * q.eval u m v))
    (hi : (innerPop.eval u m v : ℝ) = pop x (q.eval u m v / 512))
    (hc : (c.eval u m v : ℝ) = count raw x (q.eval u m v / 8)) :
    (nearBudget q a outerPop innerPop c).eval u m v =
      PathAllocation.nearBudget raw (SampleTree.K u.k) (q.eval u m v) (a.eval u m v) x := by
  have pos : 1 ≤ innerPop.eval u m v := by
    rw [← Nat.one_le_cast (α := ℝ), hi]
    exact pop_one _ (by positivity)
  have mono : innerPop.eval u m v ≤ outerPop.eval u m v := by
    rw [← Nat.cast_le (α := ℝ), hi, ho]
    exact pop_le (by rw [dist_self]; linarith)
  have len : outerPop.eval u m v ≤ u.k := by
    rw [← Nat.cast_le (α := ℝ), ho, pop, Nat.cast_le]
    exact (Finset.card_le_univ _).trans size
  change (if q.eval u m v / (↑(256 : ℕ) : ℝ) ≤ a.eval u m v then
      ↑(4 : ℕ) * sampleK.eval u m v * q.eval u m v else
      q.eval u m v * (↑(1 : ℕ) + (bitsRatio outerPop innerPop).eval u m v +
        (Nat.clog 2 (c.eval u m v) : ℝ))) = _
  rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, sampleK_eval,
    bitsRatio_eval _ _ pos mono len, ho, hi, ← bits_nat, hc, PathAllocation.nearBudget]
  split
  · exact (ite_eq_right (not_lt.mpr ‹_›)).symm
  · exact (ite_eq_left (lt_of_not_ge ‹_›)).symm

theorem nearBudget_ok (q a : Expr Γ ℝ) (outerPop innerPop c : Expr Γ ℕ)
    (h : budgetBound u.k ≤ b) (hq : q.ok u m v s b) (ha : a.ok u m v s b)
    (ho : outerPop.ok u m v s b) (hi : innerPop.ok u m v s b) (hc : c.ok u m v s b)
    (pos : 1 ≤ innerPop.eval u m v) (len : c.eval u m v ≤ u.k) :
    (nearBudget q a outerPop innerPop c).ok u m v s b := by
  have := budget_const h
  have nz : (↑(256 : ℕ) : ℝ) ≠ 0 := by norm_num
  exact ⟨⟨hq, ⟨show 256 ≤ b by omega, trivial⟩, fun _ ↦ nz⟩, ha,
    fun _ ↦ ⟨⟨⟨show 4 ≤ b by omega, trivial⟩, sampleK_ok h, by intro e; cases e⟩,
      hq, by intro e; cases e⟩,
    fun _ ↦ ⟨hq, ⟨⟨⟨show 1 ≤ b by omega, trivial⟩, bitsRatio_ok _ _ h ho hi pos,
      by intro e; cases e⟩, ⟨ceilLog_ok 2 c hc (len.trans (budget_size h)) (by decide)
        (by omega), trivial⟩, by intro e; cases e⟩, by intro e; cases e⟩⟩

section Menu
open scoped Classical
open SampleTree (budgetTape)
open OfferBudget (level_pos)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
    (D : SiteMetric X) (ω : Tape X (n+1)) (x : X) (j : Fin (n+1))

private theorem count_bound {C : Type} (raw : X → C) (r : ℝ) (c : Expr Γ ℕ)
    (size : Fintype.card X ≤ u.k) (hc : (c.eval u m v : ℝ) = count raw x r) :
    c.eval u m v ≤ u.k := by
  rw [← Nat.cast_le (α := ℝ), hc, count, Nat.cast_le]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans size)

/-- The caller supplies the two population entries and one raw name count. -/
theorem nearBudget_spec (z : SampleMenu.B u.k) (q a : Expr Γ ℝ) (o i c : Expr Γ ℕ)
    (h : budgetBound u.k ≤ b) (size : Fintype.card X ≤ u.k)
    (hq : q.ok u m v s b) (ha : a.ok u m v s b)
    (ho : o.ok u m v s b) (hi : i.ok u m v s b) (hc : c.ok u m v s b)
    (eq : q.eval u m v = OfferBudget.level j) (ea : a.eval u m v = SampleMenu.lo z)
    (eo : (o.eval u m v : ℝ) = pop x (512 * OfferBudget.level j))
    (ei : (i.eval u m v : ℝ) = pop x (OfferBudget.level j / 512))
    (ec : (c.eval u m v : ℝ) = count ((budgetTape D (n+1)).raw ω j) x
      (OfferBudget.level j / 8)) :
    (nearBudget q a o i c).eval u m v = SampleMenu.near D ω u.k x z j ∧
      (nearBudget q a o i c).ok u m v s b := by
  have hp := level_pos j
  have pos : 1 ≤ i.eval u m v := by
    rw [← Nat.one_le_cast (α := ℝ), ei]
    exact pop_one _ (by positivity)
  refine ⟨?_, nearBudget_ok _ _ _ _ _ h hq ha ho hi hc pos (count_bound x _ _ c size ec)⟩
  rw [nearBudget_eval ((budgetTape D (n+1)).raw ω j) x q a o i c size
    (eq.symm ▸ hp) (by rw [eq, eo]) (by rw [eq, ei]) (by rw [eq, ec]), eq, ea]
  rfl

/-- A single raw name count suffices at a far radius. -/
theorem farBudget_spec (r : ℝ) (q : Expr Γ ℝ) (c : Expr Γ ℕ)
    (h : budgetBound u.k ≤ b) (size : Fintype.card X ≤ u.k)
    (hq : q.ok u m v s b) (hc : c.ok u m v s b)
    (eq : q.eval u m v = OfferBudget.level j)
    (ec : (c.eval u m v : ℝ) = count ((budgetTape D (n+1)).raw ω j) x (8*r)) :
    (farBudget q c).eval u m v = SampleMenu.far D ω x j r ∧
      (farBudget q c).ok u m v s b := by
  refine ⟨?_, farBudget_ok _ _ h hq hc (count_bound x _ _ c size ec)⟩
  rw [farBudget_eval, eq, ec]
  rfl

end Menu

private theorem min_eval (x y : Expr Γ ℝ) :
    (smaller x y).eval u m v = min (x.eval u m v) (y.eval u m v) := by
  rw [min_def]
  rfl

private theorem min_ok {x y : Expr Γ ℝ} (hx : x.ok u m v s b) (hy : y.ok u m v s b) :
    (smaller x y).ok u m v s b := ⟨hx, hy, fun _ ↦ hx, fun _ ↦ hy⟩

def nearWeight (a q : Expr Γ ℝ) := smaller (lit 1).cast ((lit 512).cast * a / q)
def farWeight (a H : Expr Γ ℝ) := smaller (lit 1).cast ((lit 4).cast * a / H)

theorem nearWeight_eval (a q : Expr Γ ℝ) :
    (nearWeight a q).eval u m v = OfferBudget.nearWeight (a.eval u m v) (q.eval u m v) := by
  rw [nearWeight, min_eval, OfferBudget.nearWeight]
  change min (↑(1 : ℕ) : ℝ) (↑(512 : ℕ) * a.eval u m v / q.eval u m v) = _
  simp

theorem farWeight_eval (a H : Expr Γ ℝ) :
    (farWeight a H).eval u m v = OfferBudget.farWeight (a.eval u m v) (H.eval u m v) := by
  rw [farWeight, min_eval, OfferBudget.farWeight]
  change min (↑(1 : ℕ) : ℝ) (↑(4 : ℕ) * a.eval u m v / H.eval u m v) = _
  simp

private theorem weight_ok (d : ℕ) (a q : Expr Γ ℝ) (hd : d ≤ b) (one : 1 ≤ b)
    (ha : a.ok u m v s b) (hq : q.ok u m v s b) (pos : 0 < q.eval u m v) :
    (smaller (lit 1).cast ((lit d).cast * a / q)).ok u m v s b :=
  min_ok ⟨one, trivial⟩ ⟨⟨⟨hd, trivial⟩, ha, by intro e; cases e⟩, hq, fun _ ↦ pos.ne'⟩

theorem nearWeight_ok (a q : Expr Γ ℝ) (h : budgetBound u.k ≤ b)
    (ha : a.ok u m v s b) (hq : q.ok u m v s b) (pos : 0 < q.eval u m v) :
    (nearWeight a q).ok u m v s b :=
  weight_ok 512 a q (budget_const h) ((by decide : 1 ≤ 512).trans (budget_const h)) ha hq pos

theorem farWeight_ok (a H : Expr Γ ℝ) (h : budgetBound u.k ≤ b)
    (ha : a.ok u m v s b) (hH : H.ok u m v s b) (pos : 0 < H.eval u m v) :
    (farWeight a H).ok u m v s b := by
  have := budget_const h
  exact weight_ok 4 a H (by omega) (by omega) ha hH pos

def xi (a R : Expr Γ ℝ) : Expr Γ ℝ :=
  ((lit 1).cast / (lit 64).cast) * smaller (a / R) ((R / a) ^ 2)

theorem xi_eval (a R : Expr Γ ℝ) :
    (xi a R).eval u m v = RowCharge.xi (a.eval u m v) (R.eval u m v) := by
  change ((↑(1 : ℕ) : ℝ) / ↑(64 : ℕ)) * (smaller (a / R) ((R / a) ^ 2)).eval u m v = _
  rw [min_eval, Nat.cast_one, Nat.cast_ofNat]
  rfl

theorem xi_ok (a R : Expr Γ ℝ) (h : budgetBound u.k ≤ b)
    (ha : a.ok u m v s b) (hR : R.ok u m v s b)
    (pa : 0 < a.eval u m v) (pR : 0 < R.eval u m v) : (xi a R).ok u m v s b := by
  have := budget_const h
  have one : 1 ≤ b := by omega
  have two : 2 ≤ b := by omega
  have nz : (↑(64 : ℕ) : ℝ) ≠ 0 := by norm_num
  exact ⟨⟨⟨one, trivial⟩, ⟨show 64 ≤ b by omega, trivial⟩, fun _ ↦ nz⟩,
    min_ok ⟨ha, hR, fun _ ↦ pR.ne'⟩ ⟨one, ⟨hR, ha, fun _ ↦ pa.ne'⟩, two, two⟩,
    by intro e; cases e⟩

end OnlineMetricMatching.PathAllocation.LocalArrays.Expr
