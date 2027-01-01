module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudget
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayRewardOps
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Charge.ChargeGridLoss

/-!
# Finite losses in a sampled row

`loss_spec` evaluates the negative lower endpoint even at probability one.
`xiLoss_spec` specializes the loss to the tangent point of a marked bin.
`reference_spec` reads one indexed expression for the uniform weights through
the final ball. `referenceLoss_spec` uses coverage to justify division.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLoss

open LocalArrays LocalArrays.Expr
open ArraySites (Reads)
open Finset
open RunningTime.RAM (Poly)

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

section FiniteLoss
set_option exponentiation.threshold 400

/-- One bound for the sample parameters, literals and series traversals. -/
def budget (k : ℕ) := budgetBound k + ChargeGrid.terms k

/-- Count the terms on the natural bank with the exponent fixed by the charge grid. -/
def terms : Expr Γ ℕ := k.succ ^ 400

/-- The width is included on the small branch, including equality. -/
def loss (q : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE q (rewardLit 1)
    (logPartial q terms + rewardLit 1 / ((terms.cast + rewardLit 1) * q))
    (rewardLit 0 - logPartial (rewardLit 1 / q) terms)

/-- Loss at the tangent parameter of a dyadic bin. -/
def xiLoss (j : Expr Γ ℕ) (R : Expr Γ ℝ) : Expr Γ ℝ := loss (xi (lo j) R)

/-- Polynomial in the input size, with no dependence on probabilities or the tape. -/
theorem budget_poly : Poly budget := by
  have p := Poly.input.add (Poly.const 1)
  have t := (Poly.const 10).add Poly.input
  have a : Poly scaleBudget :=
    ((Poly.const 52).mul p).add ((Poly.const 2).mul (Poly.pow 2 Poly.input))
  have d := (((Poly.const 512).add a).add t).add (Poly.pow 3 t)
  exact ((d.add ((Poly.const 16).mul (Poly.pow 12 p))).add (Poly.const 2)).add (Poly.pow 400 p)

/-- The common bound also covers the existing sample arithmetic. -/
theorem budget_scales (hb : budget u.k ≤ b) : budgetBound u.k ≤ b :=
  (Nat.le_add_right _ _).trans hb

/-- The loop length itself and all its intermediate powers fit the same bound. -/
theorem terms_spec (hb : budget u.k ≤ b) :
    Reads u m z s b terms (ChargeGrid.terms u.k) ∧ ChargeGrid.terms u.k ≤ b := by
  have hc := budget_const (budget_scales hb)
  have len : ChargeGrid.terms u.k ≤ b := (Nat.le_add_left _ _).trans hb
  have base : u.k + 1 ≤ b := by
    have h := budget_scales hb
    unfold budgetBound at h
    omega
  have hd : 400 ≤ b := by omega
  refine ⟨⟨⟨by omega, ⟨trivial, trivial⟩, hd, hd, base, ?_⟩, rfl⟩, len⟩
  exact fun i hi ↦ (Nat.pow_le_pow_right (Nat.succ_pos u.k) hi.le).trans len

private theorem partial_eval (x : Expr Γ ℝ) (n : Expr Γ ℕ) :
    (logPartial x n).eval u m z = LogSeries.partialSum (x.eval u m z) (n.eval u m z) := by
  change (∑ i ∈ range (n.eval u m z),
    ((↑(1 : ℕ) : ℝ) - x.eval u m z) ^ (i + 1) / ((i : ℝ) + ↑(1 : ℕ))) = _
  simp [LogSeries.partialSum]

private theorem partial_ok {x : Expr Γ ℝ} {n : Expr Γ ℕ}
    (hx : x.ok u m z s b) (hn : n.ok u m z s b) (one : 1 ≤ b) (len : n.eval u m z ≤ b) :
    (logPartial x n).ok u m z s b := by
  refine ⟨hn, len, fun i hi ↦ ⟨⟨one, ⟨⟨one, trivial⟩, hx, by intro e; cases e⟩,
    ⟨trivial, trivial⟩, Nat.le_trans hi len⟩,
    ⟨⟨trivial, trivial⟩, ⟨one, trivial⟩, by intro e; cases e⟩, ?_⟩⟩
  intro _
  change (i : ℝ) + ↑(1 : ℕ) ≠ 0
  positivity

/-- The expression agrees exactly with the finite loss, on either side of one. -/
theorem loss_eval (q : Expr Γ ℝ) :
    (loss q).eval u m z = ChargeGrid.loss u.k (q.eval u m z) := by
  change (if q.eval u m z ≤ (↑(1 : ℕ) : ℝ) then
    (logPartial q terms).eval u m z +
      ↑(1 : ℕ) / (((ChargeGrid.terms u.k : ℝ) + ↑(1 : ℕ)) * q.eval u m z)
    else (↑(0 : ℕ) : ℝ) - (logPartial (rewardLit 1 / q) terms).eval u m z) = _
  rw [partial_eval, partial_eval]
  rw [show (rewardLit (Γ := Γ) 1 / q).eval u m z = (↑(1 : ℕ) : ℝ) / q.eval u m z from rfl]
  rw [show terms.eval u m z = ChargeGrid.terms u.k from rfl]
  rw [Nat.cast_one, Nat.cast_zero, ChargeGrid.loss, LogSeries.lower, LogSeries.width,
    LogSeries.argument]
  split <;> simp only [zero_sub, neg_neg]

/-- A positive probability suffices for both divisions. -/
theorem loss_ok {q : Expr Γ ℝ} (hb : budget u.k ≤ b) (hq : q.ok u m z s b)
    (pos : 0 < q.eval u m z) : (loss q).ok u m z s b := by
  obtain ⟨hn, len⟩ := terms_spec (m := m) (z := z) (s := s) hb
  have one : 1 ≤ b := (by decide : 1 ≤ 512).trans (budget_const (budget_scales hb))
  have ho : (rewardLit 1).ok u m z s b := ⟨one, trivial⟩
  have hl := hn.eval.trans_le len
  refine ⟨hq, ho, fun _ ↦ ⟨partial_ok hq hn.ok one hl,
    ⟨ho, ⟨⟨⟨hn.ok, trivial⟩, ho, by intro e; cases e⟩, hq, by intro e; cases e⟩,
      ?_⟩, by intro e; cases e⟩, fun _ ↦ ⟨⟨Nat.zero_le b, trivial⟩,
        partial_ok (x := rewardLit 1 / q) ⟨ho, hq, fun _ ↦ pos.ne'⟩ hn.ok one hl,
        by intro e; cases e⟩⟩
  intro _
  change ((ChargeGrid.terms u.k : ℝ) + ↑(1 : ℕ)) * q.eval u m z ≠ 0
  positivity

/-- The positive argument can be supplied by any local expression. -/
theorem loss_spec {q : Expr Γ ℝ} {p : ℝ} (hb : budget u.k ≤ b)
    (hq : Reads u m z s b q p) (hp : 0 < p) :
    Reads u m z s b (loss q) (ChargeGrid.loss u.k p) :=
  ⟨loss_ok hb hq.ok (hq.eval.symm ▸ hp), by rw [loss_eval, hq.eval]⟩

/-- A bin index and a strictly positive mark suffice. The bin type bounds the exponent. -/
theorem xiLoss_spec {j : Expr Γ ℕ} {R : Expr Γ ℝ} {i : SampleMenu.B u.k} {r : ℝ}
    (hb : budget u.k ≤ b) (hj : Reads u m z s b j i.val)
    (hR : Reads u m z s b R r) (hr : 0 < r) :
    Reads u m z s b (xiLoss j R) (ChargeGrid.loss u.k (RowCharge.xi (SampleMenu.lo i) r)) := by
  have h := budget_scales hb
  have len : j.eval u m z ≤ b := by
    have hi : i.val < SampleTree.top u.k + 1 := mem_range.mp i.property
    have hc := binCount_le (u := u) (m := m) (v := z)
    rw [binCount_eval, SampleTree.exponents, card_range] at hc
    exact hj.eval.trans_le (hi.le.trans (hc.trans h))
  have he : (lo j).eval u m z = SampleMenu.lo i := by rw [lo_eval, hj.eval]; rfl
  have ha := SampleMenu.lo_pos i
  apply loss_spec hb _ (RowCharge.xi_mem ha hr).1
  exact ⟨xi_ok _ _ h (lo_ok _ h hj.ok len) hR.ok (he.symm ▸ ha) (hR.eval.symm ▸ hr),
    by rw [xi_eval, he, hR.eval]⟩

end FiniteLoss

variable {V : Type*} {S : ℕ → Finset V} {v : V}

/-- Split off the last ball, which takes all remaining geometric mass. -/
theorem geometric_eq_sum (S : ℕ → Finset V) (j n : ℕ) (v : V) :
    RowCharge.geometric S j n v =
      (∑ i ∈ range n, (1/4 : ℝ)^i * (3/4) * RowCharge.uniform (S (j+i)) v) +
        (1/4 : ℝ)^n * RowCharge.uniform (S (j+n)) v := by
  induction n generalizing j with
  | zero => simp [RowCharge.geometric]
  | succ n ih =>
    simp only [RowCharge.geometric, ih]
    rw [sum_range_succ', mul_add, mul_sum]
    have shift (i : ℕ) : j + (i + 1) = j + 1 + i := by omega
    rw [pow_zero, one_mul, add_zero, ← add_assoc, add_comm (3 / 4 * _), shift n, pow_succ']
    congr 1
    · congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [shift i, pow_succ', ← mul_assoc, ← mul_assoc]
    · rw [mul_assoc]

/-- Indexed readings only up to and including the covering ball. -/
def UniformReads (u : Input) (m : Mem) {Γ : Scope} (z : Γ.Val) (s b : ℕ)
    (t : Expr Γ.indexed ℝ) (S : ℕ → Finset V) (n : ℕ) (v : V) : Prop :=
  ∀ j ≤ n, Reads u m (Γ := Γ.indexed) (z, j) s b t (RowCharge.uniform (S j) v)

/-- Use the last summand to collect the tail without evaluating any later ball. -/
def geometric (n : Expr Γ ℕ) (t : Expr Γ.indexed ℝ) : Expr Γ ℝ :=
  n.succ.sum (((rewardLit 1 / rewardLit 4).powR idx) *
    ifLE n.outer idx (rewardLit 1) (rewardLit 3 / rewardLit 4) * t)

/-- The singleton sum reads the same indexed term at zero for the extra third. -/
def reference (n : Expr Γ ℕ) (t : Expr Γ.indexed ℝ) : Expr Γ ℝ :=
  rewardLit 1 / rewardLit 3 * (lit 1).sum t + rewardLit 2 / rewardLit 3 * geometric n t

/-- Finite log loss at the reference probability of a sampled row. -/
def referenceLoss (t : Expr Γ.indexed ℝ) : Expr Γ ℝ := loss (reference last t)

variable {n : Expr Γ ℕ} {d : ℕ} {t : Expr Γ.indexed ℝ}

private theorem geometric_eval (hn : n.eval u m z = d) (ht : UniformReads u m z s b t S d v) :
    (geometric n t).eval u m z = RowCharge.geometric S 0 d v := by
  change (∑ i ∈ range (n.eval u m z + 1), ((↑(1 : ℕ) : ℝ) / ↑(4 : ℕ))^i *
    (if n.eval u m z ≤ i then ↑(1 : ℕ) else (↑(3 : ℕ) : ℝ) / ↑(4 : ℕ)) *
      t.eval u m (z, i)) = _
  rw [hn, sum_range_succ, geometric_eq_sum]
  simp only [Nat.cast_one, Nat.cast_ofNat, le_refl, ite_true, mul_one, zero_add,
    (ht d le_rfl).eval]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have h := mem_range.mp hi
  rw [ite_eq_right (not_le.mpr h), (ht i h.le).eval]

private theorem ratio_ok {i j : ℕ} (hi : i ≤ b) (hj : j ≤ b) (hp : 0 < j) :
    (rewardLit i / rewardLit j).ok u m z s b :=
  ⟨⟨hi, trivial⟩, ⟨hj, trivial⟩, fun _ ↦ (Nat.cast_pos.mpr hp : (0 : ℝ) < j).ne'⟩

/-- A finite geometric mixture requires one pass over the inclusive index range. -/
theorem geometric_spec (four : 4 ≤ b) (hn : Reads u m z s b n d) (len : d + 1 ≤ b)
    (ht : UniformReads u m z s b t S d v) :
    Reads u m z s b (geometric n t) (RowCharge.geometric S 0 d v) := by
  have one : 1 ≤ b := by omega
  have three : 3 ≤ b := by omega
  have count : n.eval u m z + 1 ≤ b := hn.eval ▸ len
  refine ⟨⟨⟨hn.ok, trivial⟩, count, fun i hi ↦ ?_⟩, geometric_eval hn.eval ht⟩
  have hi' : i ≤ d := Nat.le_of_lt_succ (by rw [← hn.eval]; exact hi)
  exact ⟨⟨⟨one, ratio_ok one four (by decide), trivial, hi'.trans (by omega)⟩,
    ⟨hn.ok, trivial, fun _ ↦ ⟨one, trivial⟩, fun _ ↦ ratio_ok three four (by decide)⟩,
    by intro e; cases e⟩, (ht i hi').ok, by intro e; cases e⟩

/-- Any covering index and any indexed implementation of the uniform weights suffice. -/
theorem reference_spec (four : 4 ≤ b) (hn : Reads u m z s b n d) (len : d + 1 ≤ b)
    (ht : UniformReads u m z s b t S d v) :
    Reads u m z s b (reference n t) (RowCharge.referenceLaw S d v) := by
  have hg := geometric_spec four hn len ht
  have one : 1 ≤ b := by omega
  have two : 2 ≤ b := by omega
  have three : 3 ≤ b := by omega
  refine ⟨⟨⟨ratio_ok one three (by decide), ⟨one, one, ?_⟩, by intro e; cases e⟩,
    ⟨ratio_ok two three (by decide), hg.ok, by intro e; cases e⟩, by intro e; cases e⟩, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact (ht 0 (Nat.zero_le d)).ok
  · change (↑(1 : ℕ) : ℝ) / ↑(3 : ℕ) * (∑ i ∈ range 1, t.eval u m (z, i)) +
      ↑(2 : ℕ) / ↑(3 : ℕ) * (geometric n t).eval u m z = _
    rw [sum_range_one, (ht 0 (Nat.zero_le d)).eval, hg.eval]
    simp [RowCharge.referenceLaw]

/-- Nonempty balls and coverage give the positive argument needed for the loss. -/
theorem referenceLoss_spec [Fintype V] (hb : budget u.k ≤ b)
    (ht : UniformReads u m z s b t S (SampleRow.last u.k) v)
    (hs : ∀ j, (S j).Nonempty) (hv : v ∈ S (SampleRow.last u.k)) :
    Reads u m z s b (referenceLoss t)
      (ChargeGrid.loss u.k (RowCharge.referenceLaw S (SampleRow.last u.k) v)) := by
  have h := budget_scales hb
  have four := (by decide : 4 ≤ 512).trans (budget_const h)
  have hn : Reads u m z s b last (SampleRow.last u.k) := ⟨last_ok h, last_eval⟩
  have len := (last_le (u := u) (m := m) (v := z)).trans h
  exact loss_spec hb (reference_spec four hn len ht) ((RowCharge.reference_valid S hs _).2.2 v hv)

end OnlineMetricMatching.PathAllocation.ArrayLoss
