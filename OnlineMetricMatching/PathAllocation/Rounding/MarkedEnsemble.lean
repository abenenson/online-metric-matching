module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleEquations

/-!
# Online rounding with auxiliary input

A controller observes a newest-first history of inputs in Y. Only the
projection to X is charged distance. For a marked request take Y = X × ℝ
and loc = Prod.fst. There is no requirement that two histories projecting
to the same sites produce the same service.

`MarkedPolicy.ofRemaining` consumes the inventory recurrence directly.
`MarkedPolicy.row` fixes one row for the entire history. The uniform
estimate `MarkedPolicy.expected_cost` holds separately for every prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X Y L : Type} [Fintype X] [Fintype L] {D n : ℕ}

/-- Service and cumulative loads in ticks, before dividing by D. -/
structure MarkedPolicy (v : L → X) (D : ℕ) (loc : Y → X) where
  positive : 0 < D
  service : ∀ {n : ℕ}, (Fin n → Y) → Y → X → ℕ
  load : ∀ {n : ℕ}, (Fin n → Y) → X → ℤ
  initial : ∀ x : Fin 0 → Y, load x = 0
  update : ∀ {n : ℕ} (x : Fin n → Y) a, n+1 ≤ Fintype.card L →
    ∀ z, load (push a x) z = load x z + service x a z
  total : ∀ {n : ℕ} (x : Fin n → Y) a, n+1 ≤ Fintype.card L → ∑ z, service x a z = D
  feasible : ∀ {n : ℕ} (x : Fin n → Y), n ≤ Fintype.card L →
    ∀ z, load x z ≤ D * inventory v z

namespace MarkedPolicy

/-- The inventory at a site is the number of labels located there.
Subtract the remaining ticks in ℤ so no truncation lemma is needed. -/
def ofRemaining (v : L → X) (D : ℕ) (loc : Y → X) (hd : 0 < D)
    (service : ∀ {n : ℕ}, (Fin n → Y) → Y → X → ℕ)
    (remaining : ∀ {n : ℕ}, (Fin n → Y) → X → ℕ)
    (init : ∀ (x : Fin 0 → Y) z, (remaining x z : ℤ) = D * inventory v z)
    (balance : ∀ {n : ℕ} (x : Fin n → Y) a, n+1 ≤ Fintype.card L →
      ∀ z, remaining (push a x) z + service x a z = remaining x z)
    (total : ∀ {n : ℕ} (x : Fin n → Y) a, n+1 ≤ Fintype.card L → ∑ z, service x a z = D) :
    MarkedPolicy v D loc where
  positive := hd
  service := service
  load x z := D * inventory v z - remaining x z
  initial x := by funext z; simp [init]
  update x a h z := by have := balance x a h z; omega
  total := total
  feasible x _ z := sub_le_self _ (by positivity)

variable {v : L → X} {loc : Y → X} (P : MarkedPolicy v D loc)

/-- Service at each occurrence, computed on the actual earlier inputs.
Index zero is the most recent request, as for physical label tuples. -/
def ticks : {n : ℕ} → (Fin n → Y) → Fin n → X → ℕ
  | 0, _ => Fin.elim0
  | _+1, y => push (P.service (Fin.tail y) (y 0)) (ticks (Fin.tail y))

theorem ticks_push (x : Fin n → Y) (a : Y) :
    P.ticks (push a x) = push (P.service x a) (P.ticks x) := by
  rw [ticks]
  rfl

theorem load_eq_sum (x : Fin n → Y) (h : n ≤ Fintype.card L) (z : X) :
    P.load x z = ∑ i, (P.ticks x i z : ℤ) := by
  induction x using Fin.consInduction with
  | elim0 => simp [P.initial]
  | cons a x ih =>
    rw [P.update x a h, P.ticks_push, Fin.sum_univ_succ, ih (Nat.le_of_succ_le h)]
    simp [push, add_comm]

variable [MetricSpace X] (H : Levels X)

/-- The cost in tick units, with no averaging over marks. -/
def bill (x : Fin n → Y) : ℝ := ∑ i, tickCost (loc (x i)) (P.ticks x i)

theorem bill_push (x : Fin n → Y) (a : Y) :
    P.bill (push a x) = tickCost (loc a) (P.service x a) + P.bill x := by
  unfold bill
  rw [P.ticks_push, Fin.sum_univ_succ]
  simp [push]

abbrev At (x : Fin n → Y) := {p : Ensemble H v D n // mass p.rows = P.load x}

theorem room (x : Fin n → Y) (p : P.At H x) (a : Y) (h : n+1 ≤ Fintype.card L) :
    ∀ z, mass p.val.rows z + P.service x a z ≤ D * inventory v z := by
  intro z
  rw [p.property, ← P.update x a h z]
  exact P.feasible _ h _

variable [DecidableEq L] [ScanOrder X] [ScanOrder L]

/-- The prefix state is computed before any row index is inspected. -/
def run : {n : ℕ} → (x : Fin n → Y) → n ≤ Fintype.card L → P.At H x
  | 0, x, _ => ⟨Ensemble.empty H v D, by rw [P.initial]; funext; simp [Ensemble.empty, mass]⟩
  | _+1, y, h =>
    let p := run (Fin.tail y) (Nat.le_of_succ_le h)
    let t := p.val.extend P.positive (loc (y 0)) _ (P.total (Fin.tail y) (y 0) h)
      (P.room H _ p (y 0) h)
    ⟨t.1, by
      funext z
      rw [t.2.2.exactLoad, p.property, ← P.update _ _ h, push, Fin.cons_self_tail]⟩

theorem run_push (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) :
    (P.run H (push a x) h).val =
      (P.run H x (Nat.le_of_succ_le h)).val.advance P.positive (loc a) _
        (P.total x a h) (P.room H x (P.run H x (Nat.le_of_succ_le h)) a h) := by
  rw [run]
  rfl

def step (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) :
    Σ c, Ensemble.Step (P.run H x (Nat.le_of_succ_le h)).val
      (P.run H (push a x) h).val (loc a) (P.service x a) c := by
  rw [P.run_push]
  exact ((P.run H x (Nat.le_of_succ_le h)).val.extend P.positive (loc a) _ (P.total x a h)
    (P.room H x (P.run H x (Nat.le_of_succ_le h)) a h)).2

/-- The movement instructions depend only on the marked prefix, not on
the row used by the physical rule. -/
def commands (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) :
    let p := (P.run H x (Nat.le_of_succ_le h)).val
    let q := (P.run H (push a x) h).val
    {ts : List (Instruction D X) // ts.length ≤ (4 * H.top + 3) * D ∧
      ts.foldl Instruction.exec (some (addRequest p.rows (loc a), p.movement)) =
        some (q.rows, q.movement)} := by
  obtain ⟨c, t⟩ := P.step H x a h
  obtain ⟨ts, l, r⟩ := t.walk.script
  exact ⟨ts, l, by rw [t.add]; exact r _⟩

def row (i : Fin D) : Rule Y L where
  run x h := ((P.run H x h).val.pair i).real
  legal x h := ((P.run H x h).val.pair i).legal
  past x a h := (P.step H x a h).2.past i

theorem paid (x : Fin n → Y) (h : n ≤ Fintype.card L) (i : Fin D) :
    cost v (loc ∘ x) ((P.row H i).run x h) +
      ((P.run H x h).val.pair i).liability v ≤ (P.run H x h).val.movement i := by
  induction x using Fin.consInduction with
  | elim0 => simp [run, Ensemble.empty, Pairing.liability, potential, cost]
  | cons a x ih =>
    have e : loc ∘ push a x = push (loc a) (loc ∘ x) := by
      funext r
      cases r using Fin.cases <;> rfl
    rw [e]
    exact (P.step H x a h).2.paid_push _ i (ih (Nat.le_of_succ_le h))

theorem movement_bound (x : Fin n → Y) (h : n ≤ Fintype.card L) :
    ∑ i, (P.run H x h).val.movement i ≤ 9 * P.bill x := by
  induction x using Fin.consInduction with
  | elim0 => simp [run, Ensemble.empty, bill]
  | cons a x ih =>
    obtain ⟨c, t⟩ := P.step H x a h
    rw [t.add, P.bill_push, mul_add, add_comm (9 * tickCost _ _)]
    simp only [Pi.add_apply, sum_add_distrib]
    exact add_le_add (ih (Nat.le_of_succ_le h)) t.budget

/-- Uniform over one row index fixed for the full history. -/
theorem expected_cost (x : Fin n → Y) (h : n ≤ Fintype.card L) :
    (∑ i, (D : ℝ)⁻¹ * cost v (loc ∘ x) ((P.row H i).run x h)) ≤
      9 * (P.bill x / D) := by
  rw [← mul_sum, ← mul_div_assoc, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum ?_) (P.movement_bound H x h))
    (by positivity)
  intro i _
  have z : 0 ≤ ((P.run H x h).val.pair i).liability v := potential_nonneg _ _ _
  exact (le_add_of_nonneg_right z).trans (P.paid H x h i)

/-- The marked specialization charges exactly the first coordinate. -/
theorem marked_cost (Q : MarkedPolicy v D (Prod.fst : X × ℝ → X))
    (x : Fin n → X × ℝ) (h : n ≤ Fintype.card L) :
    (∑ i, (D : ℝ)⁻¹ * cost v (Prod.fst ∘ x) ((Q.row H i).run x h)) ≤
      9 * ((∑ r, tickCost (x r).1 (Q.ticks x r)) / D) :=
  Q.expected_cost H x h

end MarkedPolicy
end OnlineMetricMatching.PathAllocation
