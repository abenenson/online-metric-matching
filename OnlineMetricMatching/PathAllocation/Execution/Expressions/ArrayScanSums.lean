module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayScanSumsSlots
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales

/-!
# Sums over padded arrays

`Expr.sumSlots` and `Expr.sumNSlots` test every address but run the summand
only at a positive test. Their evaluation lemmas identify the result with
the sum over logical indices. The safety lemmas require no bounds on the
body at holes. `Expr.head` and `Expr.tail` recover the row and column.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- A positive test picks out exactly the keys. Its magnitude is immaterial. -/
theorem Slots.sum_guarded {A M : Type} [Fintype A] [AddCommMonoid M] (S : Slots A)
    (active : ℕ → ℕ) (term : ℕ → M) (f : A → M)
    (test : ∀ j < S.size, 0 < active j ↔ ∃ i, S.key i = j)
    (body : ∀ i, term (S.key i) = f i) :
    ∑ j ∈ Finset.range S.size, (if active j ≤ 0 then 0 else term j) = ∑ i, f i := by
  apply S.sum_range
  · intro i
    rw [ite_eq_right ((test _ (S.bounded i)).mpr ⟨i, rfl⟩).not_ge, body]
  · intro j hj miss
    exact ite_eq_left (le_of_not_gt (mt (test j hj).mp miss))

namespace Expr
variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- Sum a real expression over active addresses. -/
def sumSlots (count : Expr Γ ℕ) (active : Expr Γ.indexed ℕ)
    (term : Expr Γ.indexed ℝ) : Expr Γ ℝ :=
  sum count (ifLE active (lit 0) (lit 0).cast term)

/-- Sum a natural expression over active addresses. -/
def sumNSlots (count : Expr Γ ℕ) (active term : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  sumN count (ifLE active (lit 0) (lit 0) term)

section
variable {A : Type} (S : Slots A) {count : Expr Γ ℕ} {active : Expr Γ.indexed ℕ}

/-- Correctness needs the summand's value only on the image of the layout. -/
theorem sumSlots_eval [Fintype A] {term : Expr Γ.indexed ℝ} (f : A → ℝ)
    (len : count.eval u a v = S.size)
    (test : ∀ j < S.size, 0 < active.eval u a (v, j) ↔ ∃ i, S.key i = j)
    (body : ∀ i, term.eval u a (v, S.key i) = f i) :
    (sumSlots count active term).eval u a v = ∑ i, f i := by
  change ∑ j ∈ Finset.range (count.eval u a v),
    (if active.eval u a (v, j) ≤ 0 then (↑(0 : ℕ) : ℝ) else term.eval u a (v, j)) = _
  rw [len, Nat.cast_zero]
  exact S.sum_guarded (fun j ↦ active.eval u a (v, j)) (fun j ↦ term.eval u a (v, j)) f test body

/-- Only the test runs at unused addresses. -/
theorem sumSlots_ok {term : Expr Γ.indexed ℝ} (hc : count.ok u a v s b)
    (len : count.eval u a v = S.size) (bound : S.size ≤ b)
    (ha : ∀ j < S.size, active.ok u a (v, j) s b)
    (test : ∀ j < S.size, 0 < active.eval u a (v, j) ↔ ∃ i, S.key i = j)
    (body : ∀ i, term.ok u a (v, S.key i) s b) :
    (sumSlots count active term).ok u a v s b := by
  refine ⟨hc, len.trans_le bound, fun j hj ↦ ?_⟩
  rw [len] at hj
  refine ⟨ha j hj, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩, fun h ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (test j hj).mp (lt_of_not_ge h)
  exact body i

/-- Natural sums use the same test and the same layout. -/
theorem sumNSlots_eval [Fintype A] {term : Expr Γ.indexed ℕ} (f : A → ℕ)
    (len : count.eval u a v = S.size)
    (test : ∀ j < S.size, 0 < active.eval u a (v, j) ↔ ∃ i, S.key i = j)
    (body : ∀ i, term.eval u a (v, S.key i) = f i) :
    (sumNSlots count active term).eval u a v = ∑ i, f i := by
  change ∑ j ∈ Finset.range (count.eval u a v),
    (if active.eval u a (v, j) ≤ 0 then 0 else term.eval u a (v, j)) = _
  rw [len]
  exact S.sum_guarded (fun j ↦ active.eval u a (v, j)) (fun j ↦ term.eval u a (v, j)) f test body

/-- Each active natural summand is a loop count. No bound on the total is needed. -/
theorem sumNSlots_ok {term : Expr Γ.indexed ℕ} (hc : count.ok u a v s b)
    (len : count.eval u a v = S.size) (bound : S.size ≤ b)
    (ha : ∀ j < S.size, active.ok u a (v, j) s b)
    (test : ∀ j < S.size, 0 < active.eval u a (v, j) ↔ ∃ i, S.key i = j)
    (body : ∀ i, term.ok u a (v, S.key i) s b ∧ term.eval u a (v, S.key i) ≤ b) :
    (sumNSlots count active term).ok u a v s b := by
  refine ⟨hc, len.trans_le bound, fun j hj ↦ ?_⟩
  rw [len] at hj
  refine ⟨⟨ha j hj, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun h ↦ ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := (test j hj).mp (lt_of_not_ge h)
    exact (body i).1
  · change (if active.eval u a (v, j) ≤ 0 then 0 else term.eval u a (v, j)) ≤ b
    split
    · exact Nat.zero_le _
    · next h =>
      obtain ⟨i, rfl⟩ := (test j hj).mp (lt_of_not_ge h)
      exact (body i).2

end

/-- Row number of a row-major address. -/
def head (code stride : Expr Γ ℕ) : Expr Γ ℕ := code.divN stride

/-- Column number within the row. -/
def tail (code stride : Expr Γ ℕ) : Expr Γ ℕ := code.modN stride

variable {code stride : Expr Γ ℕ} {i j W : ℕ}

/-- Decode the row even when other columns in the same row are unused. -/
theorem head_eval (key : code.eval u a v = i * W + j) (width : stride.eval u a v = W)
    (col : j < W) : (code.head stride).eval u a v = i := by
  rw [head, divN_eval, key, width, Slots.row_div i col]

/-- Decode a column using the physical width. -/
theorem tail_eval (key : code.eval u a v = i * W + j) (width : stride.eval u a v = W)
    (col : j < W) : (code.tail stride).eval u a v = j := by
  rw [tail, modN_eval, key, width, Slots.row_mod i col]

/-- Safety of row decoding for a bounded address and positive bounded width. -/
theorem head_ok (hc : code.ok u a v s b) (hs : stride.ok u a v s b)
    (len : code.eval u a v ≤ b) (pos : 0 < stride.eval u a v)
    (bound : stride.eval u a v ≤ b) : (code.head stride).ok u a v s b :=
  divN_ok code stride hc hs len pos bound

/-- Safety of column decoding with the same budget as row decoding. -/
theorem tail_ok (hc : code.ok u a v s b) (hs : stride.ok u a v s b)
    (len : code.eval u a v ≤ b) (pos : 0 < stride.eval u a v)
    (bound : stride.eval u a v ≤ b) : (code.tail stride).ok u a v s b :=
  modN_ok code stride hc hs len pos bound

end Expr
end OnlineMetricMatching.PathAllocation.LocalArrays
