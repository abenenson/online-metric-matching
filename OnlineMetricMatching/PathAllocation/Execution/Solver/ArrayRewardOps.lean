module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales
public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleGrid

/-!
# Reward arithmetic on local arrays

`logUpper` uses a bounded sum of counted powers. The two slopes test the exact
masses before evaluating either series. `roundUp` shifts a signed coordinate
to a nonnegative ceiling search and subtracts the offset in the real bank.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Expr

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- Real literal from the natural bank. -/
def rewardLit (k : ℕ) : Expr Γ ℝ := (lit k).cast

/-- The first n terms evaluated by a single sum of counted powers. -/
def logPartial (x : Expr Γ ℝ) (n : Expr Γ ℕ) : Expr Γ ℝ :=
  n.sum (((rewardLit 1 - x.outer).powR idx.succ) / (idx.cast + rewardLit 1))

/-- Upper endpoint of the logarithm enclosure. Only the large branch needs
a reciprocal or the remainder bound. -/
def logUpper (x : Expr Γ ℝ) (n : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE x (rewardLit 1) (rewardLit 0 - logPartial x n)
    (logPartial (rewardLit 1 / x) n + rewardLit 1 / ((n.cast + rewardLit 1) * (rewardLit 1 / x)))

/-- Quadratic factor in the tail reward. -/
def psi (t : Expr Γ ℝ) : Expr Γ ℝ := rewardLit 2 + t - t ^ 2 / rewardLit 4

/-- The mass derivative vanishes at both constant tails. -/
def tailApprox (n : Expr Γ ℕ) (β p t : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE p (rewardLit 0) (rewardLit 0) (ifLE (rewardLit 1) p (rewardLit 0)
    (t + rewardLit 100 / β * (logUpper (rewardLit 1 - p) n - logUpper p n) +
      β * psi t * (rewardLit 1 - rewardLit 2 * p)))

/-- Zero flow skips the offer derivative. -/
def offerApprox (n : Expr Γ ℕ) (δ ω y t : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE y (rewardLit 0) (rewardLit 0)
    (rewardLit 100 / δ * (logUpper (rewardLit 2 * ω) n + rewardLit 1 - logUpper y n) +
      (rewardLit 2 + t - δ * t ^ 2 / rewardLit 2))

/-- Search up to twice the unsigned offset, including the right endpoint. -/
def roundUp (L D : Expr Γ ℕ) (x : Expr Γ ℝ) : Expr Γ ℝ :=
  let m := L.mul D
  let i := (x * D.cast + m.cast).ceilUpTo (m.add m)
  (i.cast - m.cast) / D.cast

private theorem num_ok {k : ℕ} (h : k ≤ b) : (rewardLit (Γ := Γ) k).ok u a v s b :=
  ⟨h, trivial⟩

private theorem plus {x y : Expr Γ ℝ} (hx : x.ok u a v s b) (hy : y.ok u a v s b) :
    (x + y).ok u a v s b := ⟨hx, hy, by intro e; cases e⟩

private theorem minus {x y : Expr Γ ℝ} (hx : x.ok u a v s b) (hy : y.ok u a v s b) :
    (x - y).ok u a v s b := ⟨hx, hy, by intro e; cases e⟩

private theorem times {x y : Expr Γ ℝ} (hx : x.ok u a v s b) (hy : y.ok u a v s b) :
    (x * y).ok u a v s b := ⟨hx, hy, by intro e; cases e⟩

private theorem quotient {x y : Expr Γ ℝ} (hx : x.ok u a v s b) (hy : y.ok u a v s b)
    (h : 0 < y.eval u a v) : (x / y).ok u a v s b := ⟨hx, hy, fun _ ↦ h.ne'⟩

private theorem square {x : Expr Γ ℝ} (hx : x.ok u a v s b) (h : 2 ≤ b) :
    (x ^ 2).ok u a v s b := ⟨by omega, hx, h, h⟩

private theorem series_eval (x : Expr Γ ℝ) (n : Expr Γ ℕ) :
    (logPartial x n).eval u a v = LogSeries.partialSum (x.eval u a v) (n.eval u a v) := by
  change (∑ i ∈ Finset.range (n.eval u a v),
    ((↑(1 : ℕ) : ℝ) - x.eval u a v) ^ (i + 1) / ((i : ℝ) + ↑(1 : ℕ))) = _
  simp [LogSeries.partialSum]

private theorem series_ok (x : Expr Γ ℝ) (n : Expr Γ ℕ) (hx : x.ok u a v s b)
    (hn : n.ok u a v s b) (one : 1 ≤ b) (len : n.eval u a v ≤ b) :
    (logPartial x n).ok u a v s b := by
  refine ⟨hn, len, fun i hi ↦ ?_⟩
  apply quotient
  · exact ⟨one, minus (num_ok one) (show x.outer.ok u a (v, i) s b from hx),
      ⟨trivial, trivial⟩, Nat.le_trans hi len⟩
  · exact plus (show (idx (Γ := Γ)).cast.ok u a (v, i) s b from ⟨trivial, trivial⟩)
      (num_ok one)
  · change 0 < (i : ℝ) + ↑(1 : ℕ)
    positivity

/-- Exact evaluation for any truncation length, including zero. -/
theorem logUpper_eval (x : Expr Γ ℝ) (n : Expr Γ ℕ) :
    (logUpper x n).eval u a v = LogSeries.upper (x.eval u a v) (n.eval u a v) := by
  change (if x.eval u a v ≤ (↑(1 : ℕ) : ℝ) then
    (↑(0 : ℕ) : ℝ) - (logPartial x n).eval u a v else
    (logPartial (rewardLit 1 / x) n).eval u a v +
      ↑(1 : ℕ) / (((n.eval u a v : ℝ) + ↑(1 : ℕ)) * (↑(1 : ℕ) / x.eval u a v))) = _
  rw [series_eval, series_eval]
  rw [show (rewardLit (Γ := Γ) 1 / x).eval u a v = (↑(1 : ℕ) : ℝ) / x.eval u a v from rfl]
  simp only [Nat.cast_one, Nat.cast_zero, LogSeries.upper, LogSeries.width, LogSeries.argument]
  split <;> simp_all

/-- Both loops are bounded by the term count. On the reciprocal branch the
comparison itself certifies positivity of the argument. -/
theorem logUpper_ok (x : Expr Γ ℝ) (n : Expr Γ ℕ) (hx : x.ok u a v s b)
    (hn : n.ok u a v s b) (one : 1 ≤ b) (len : n.eval u a v ≤ b) :
    (logUpper x n).ok u a v s b := by
  have ho : (rewardLit 1).ok u a v s b := num_ok one
  refine ⟨hx, ho, fun _ ↦ minus (num_ok (Nat.zero_le b)) (series_ok x n hx hn one len), ?_⟩
  intro h
  change ¬x.eval u a v ≤ (↑(1 : ℕ) : ℝ) at h
  have hp := lt_trans (by positivity : (0 : ℝ) < ↑(1 : ℕ)) (lt_of_not_ge h)
  have hr := quotient ho hx hp
  have hc : n.cast.ok u a v s b := ⟨hn, trivial⟩
  refine plus (series_ok _ _ hr hn one len) (quotient ho (times (plus hc ho) hr) ?_)
  change 0 < ((n.eval u a v : ℝ) + ↑(1 : ℕ)) * (↑(1 : ℕ) / x.eval u a v)
  positivity

/-- Evaluation of the tail polynomial. -/
theorem psi_eval (t : Expr Γ ℝ) :
    (psi t).eval u a v = PathAllocation.psi (t.eval u a v) := by
  change (↑(2 : ℕ) : ℝ) + t.eval u a v - t.eval u a v ^ 2 / ↑(4 : ℕ) = _
  simp [PathAllocation.psi]

/-- The largest literal is four. -/
theorem psi_ok (t : Expr Γ ℝ) (ht : t.ok u a v s b) (four : 4 ≤ b) :
    (psi t).ok u a v s b := by
  have two : 2 ≤ b := by omega
  refine minus (plus (num_ok two) ht) (quotient (square ht two) (num_ok four) ?_)
  change (0 : ℝ) < ↑(4 : ℕ)
  positivity

/-- The two comparisons implement precisely the open interval test. -/
theorem tailApprox_eval (n : Expr Γ ℕ) (β p t : Expr Γ ℝ) :
    (tailApprox n β p t).eval u a v =
      Smooth.tailApprox (n.eval u a v) (β.eval u a v) (p.eval u a v) (t.eval u a v) := by
  change (if p.eval u a v ≤ (↑(0 : ℕ) : ℝ) then (↑(0 : ℕ) : ℝ)
    else if (↑(1 : ℕ) : ℝ) ≤ p.eval u a v then (↑(0 : ℕ) : ℝ)
    else t.eval u a v + ↑(100 : ℕ) / β.eval u a v *
      ((logUpper (rewardLit 1 - p) n).eval u a v - (logUpper p n).eval u a v) +
      β.eval u a v * (psi t).eval u a v * (↑(1 : ℕ) - ↑(2 : ℕ) * p.eval u a v)) = _
  rw [logUpper_eval, logUpper_eval, psi_eval,
    show (rewardLit (Γ := Γ) 1 - p).eval u a v = (↑(1 : ℕ) : ℝ) - p.eval u a v from rfl]
  push_cast
  unfold Smooth.tailApprox
  split_ifs <;> first | rfl | grind

/-- Only an interior mass needs a positive scale. -/
theorem tailApprox_ok (n : Expr Γ ℕ) (β p t : Expr Γ ℝ) (hn : n.ok u a v s b)
    (hβ : β.ok u a v s b) (hp : p.ok u a v s b) (ht : t.ok u a v s b)
    (budget : 100 ≤ b) (len : n.eval u a v ≤ b)
    (pos : 0 < p.eval u a v → p.eval u a v < 1 → 0 < β.eval u a v) :
    (tailApprox n β p t).ok u a v s b := by
  have one : 1 ≤ b := by omega
  have ho : (rewardLit 1).ok u a v s b := num_ok one
  have hz : (rewardLit 0).ok u a v s b := num_ok (Nat.zero_le b)
  refine ⟨hp, hz, fun _ ↦ hz, fun h ↦ ⟨ho, hp, fun _ ↦ hz, fun g ↦ ?_⟩⟩
  change ¬p.eval u a v ≤ (↑(0 : ℕ) : ℝ) at h
  change ¬(↑(1 : ℕ) : ℝ) ≤ p.eval u a v at g
  rw [Nat.cast_zero] at h
  rw [Nat.cast_one] at g
  have hdiv := quotient (num_ok budget) hβ (pos (lt_of_not_ge h) (lt_of_not_ge g))
  exact plus (plus ht (times hdiv (minus (logUpper_ok _ n (minus ho hp) hn one len)
    (logUpper_ok p n hp hn one len)))) (times (times hβ (psi_ok t ht (by omega)))
      (minus ho (times (num_ok (show 2 ≤ b by omega)) hp)))

/-- Evaluation, including the exact zero-flow test. -/
theorem offerApprox_eval (n : Expr Γ ℕ) (δ ω y t : Expr Γ ℝ) :
    (offerApprox n δ ω y t).eval u a v =
      Smooth.offerApprox (n.eval u a v) (δ.eval u a v) (ω.eval u a v) (y.eval u a v)
        (t.eval u a v) := by
  change (if y.eval u a v ≤ (↑(0 : ℕ) : ℝ) then (↑(0 : ℕ) : ℝ)
    else ↑(100 : ℕ) / δ.eval u a v *
      ((logUpper (rewardLit 2 * ω) n).eval u a v + ↑(1 : ℕ) - (logUpper y n).eval u a v) +
      (↑(2 : ℕ) + t.eval u a v - δ.eval u a v * t.eval u a v ^ 2 / ↑(2 : ℕ))) = _
  rw [logUpper_eval, logUpper_eval,
    show (rewardLit (Γ := Γ) 2 * ω).eval u a v = (↑(2 : ℕ) : ℝ) * ω.eval u a v from rfl]
  push_cast
  by_cases h : 0 < y.eval u a v <;> simp [Smooth.offerApprox, h, ← not_lt]

/-- The scale is used as a divisor only at positive flow. -/
theorem offerApprox_ok (n : Expr Γ ℕ) (δ ω y t : Expr Γ ℝ) (hn : n.ok u a v s b)
    (hδ : δ.ok u a v s b) (hω : ω.ok u a v s b) (hy : y.ok u a v s b)
    (ht : t.ok u a v s b) (budget : 100 ≤ b) (len : n.eval u a v ≤ b)
    (pos : 0 < y.eval u a v → 0 < δ.eval u a v) :
    (offerApprox n δ ω y t).ok u a v s b := by
  have one : 1 ≤ b := by omega
  have two : 2 ≤ b := by omega
  have hz : (rewardLit 0).ok u a v s b := num_ok (Nat.zero_le b)
  have h2 : (rewardLit 2).ok u a v s b := num_ok two
  refine ⟨hy, hz, fun _ ↦ hz, fun h ↦ ?_⟩
  change ¬y.eval u a v ≤ (↑(0 : ℕ) : ℝ) at h
  rw [Nat.cast_zero] at h
  have hdiv := quotient (num_ok budget) hδ (pos (lt_of_not_ge h))
  refine plus (times hdiv (minus (plus (logUpper_ok _ n (times h2 hω) hn one len)
    (num_ok one)) (logUpper_ok y n hy hn one len)))
    (minus (plus h2 ht) (quotient (times hδ (square ht two)) h2 ?_))
  change (0 : ℝ) < ↑(2 : ℕ)
  positivity

/-- On the signed interval the ceiling cap cannot truncate the answer. -/
theorem roundUp_eval (L D : Expr Γ ℕ) (x : Expr Γ ℝ)
    (bound : |x.eval u a v| ≤ L.eval u a v) :
    (roundUp L D x).eval u a v = Smooth.roundUp (L.eval u a v) (D.eval u a v)
      (x.eval u a v) := by
  let m := L.mul D
  let z := x * D.cast + m.cast
  have cap : z.eval u a v ≤ ((m.add m).eval u a v : ℝ) := by
    change x.eval u a v * ↑(D.eval u a v) + ↑(L.eval u a v * D.eval u a v) ≤
      (↑(L.eval u a v * D.eval u a v + L.eval u a v * D.eval u a v) : ℝ)
    push_cast
    exact add_le_add_left (mul_le_mul_of_nonneg_right (abs_le.mp bound).2
      (Nat.cast_nonneg _)) _
  change (↑((z.ceilUpTo (m.add m)).eval u a v) - (m.eval u a v : ℝ)) / ↑(D.eval u a v) = _
  rw [ceilUpTo_eval z _ cap]
  rfl

/-- Safety holds even when the search truncates. The multiplier is bounded
by the loop budget since the denominator is positive. -/
theorem roundUp_ok (L D : Expr Γ ℕ) (x : Expr Γ ℝ) (hL : L.ok u a v s b)
    (hD : D.ok u a v s b) (hx : x.ok u a v s b) (pos : 0 < D.eval u a v)
    (den : D.eval u a v ≤ b) (len : 2 * L.eval u a v * D.eval u a v ≤ b) :
    (roundUp L D x).ok u a v s b := by
  rw [mul_assoc, two_mul] at len
  let m := L.mul D
  have hm : m.eval u a v ≤ b := (Nat.le_add_right ..).trans len
  have hl := (Nat.le_mul_of_pos_right (L.eval u a v) pos).trans hm
  have ok : m.ok u a v s b := ⟨hL, hD, hl, den⟩
  have hc : m.cast.ok u a v s b := ⟨ok, trivial⟩
  have hd : D.cast.ok u a v s b := ⟨hD, trivial⟩
  have hi := ceilUpTo_ok _ (m.add m) (plus (times hx hd) hc) ⟨ok, ok, hm⟩ len
  have hic : ((x * D.cast + m.cast).ceilUpTo (m.add m)).cast.ok u a v s b :=
    ⟨hi, trivial⟩
  exact quotient (minus hic hc) hd (Nat.cast_pos.mpr pos)

end OnlineMetricMatching.PathAllocation.LocalArrays.Expr
