module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleRouting

/-!
# Online rounding on a finite tree

A fixed fractional policy provides a service vector in D ticks on each
arrival. All D rows advance together, before looking up the selected row.
`Policy.rounded` is a lottery over irrevocable rules. The movement and
physical cost estimates apply to every feasible prefix, including zero cost.

* `Levels.transfer` rearranges two paths and moves a single tick.
* `Levels.request` realizes the full service vector with integral capacities.
* `Pairing.serve` gives the physical update and its potential inequality.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X : Type} [Fintype X] [MetricSpace X] {D : ℕ}

variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ}

/-- The cumulative load is counted in ticks, exactly as in the service vectors. -/
structure Policy (v : L → X) (D : ℕ) where
  positive : 0 < D
  service : ∀ {n : ℕ}, (Fin n → X) → X → X → ℕ
  load : ∀ {n : ℕ}, (Fin n → X) → X → ℤ
  initial : ∀ x : Fin 0 → X, load x = 0
  update : ∀ {n : ℕ} (x : Fin n → X) a, n+1 ≤ Fintype.card L →
    ∀ z, load (push a x) z = load x z + service x a z
  total : ∀ {n : ℕ} (x : Fin n → X) a, n+1 ≤ Fintype.card L → ∑ z, service x a z = D
  feasible : ∀ {n : ℕ} (x : Fin n → X), n ≤ Fintype.card L →
    ∀ z, load x z ≤ D * inventory v z

/-- All row states coexist. No random index is stored. -/
structure Ensemble (H : Levels X) (v : L → X) (D n : ℕ) where
  rows : Rows D X
  good : H.Good rows
  pair : Fin D → Pairing L n
  rep : ∀ i, inventory (v ∘ (pair i).virtual) = rows i
  movement : Fin D → ℝ

/-- One local instruction, addressing just one row and two leaves. -/
structure Instruction (D : ℕ) (X : Type) where
  row : Fin D
  src : X
  dst : X

abbrev MachineState (D : ℕ) (X : Type) := Rows D X × (Fin D → ℝ)

/-- Reject a move from an empty source. Otherwise update just its two
entries and charge the distance to its row. -/
def Instruction.exec (s : Option (MachineState D X)) (t : Instruction D X) :
    Option (MachineState D X) :=
  s.bind fun (r, c) ↦
    if 0 < r t.row t.src then
      some (move r t.row t.src t.dst, c + charge t.row (dist t.src t.dst))
    else none

omit [Fintype X] in
def Walk.script {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ} (w : Walk R S c fuel) :
    {ts : List (Instruction D X) // ts.length ≤ fuel ∧
      ∀ d : Fin D → ℝ, ts.foldl Instruction.exec (some (R, d)) = some (S, d+c)} := by
  induction w with
  | stay => exact ⟨[], le_rfl, by simp⟩
  | step R i a b l => exact ⟨[⟨i, a, b⟩], le_rfl, by simp [Instruction.exec, l]⟩
  | relax _ le ih =>
    obtain ⟨ts, lt, run⟩ := ih
    exact ⟨ts, lt.trans le, run⟩
  | join _ _ ih ih' =>
    obtain ⟨ts, lt, run⟩ := ih
    obtain ⟨us, lu, run'⟩ := ih'
    exact ⟨ts ++ us, by rw [List.length_append]; exact Nat.add_le_add lt lu,
      fun d ↦ by rw [List.foldl_append, run, run', add_assoc]⟩

namespace Ensemble

variable {H : Levels X} {v : L → X}

def empty (H : Levels X) (v : L → X) (D : ℕ) : Ensemble H v D 0 where
  rows := 0
  good := ⟨fun _ _ ↦ le_rfl, by intros; simp [Levels.count]⟩
  pair _ := ⟨Fin.elim0, fun {i} ↦ i.elim0, Equiv.refl L⟩
  rep _ := by funext; simp [inventory]
  movement := 0

omit [Fintype L] [DecidableEq L] in
theorem size (p : Ensemble H v D n) (i : Fin D) : ∑ z, p.rows i z = (n : ℤ) := by
  rw [← p.rep i]
  unfold inventory
  rw [sum_comm]
  simp [unitAt]

/-- One simultaneous update, including its actual per-row movement certificate. -/
structure Step (p : Ensemble H v D n) (q : Ensemble H v D (n+1)) (a : X)
    (s : X → ℕ) (c : Fin D → ℝ) where
  walk : Walk (addRequest p.rows a) q.rows c ((4 * H.top + 3) * D)
  exactLoad : ∀ z, mass q.rows z = mass p.rows z + s z
  capacity : ∀ i z, q.rows i z ≤ inventory v z
  past : ∀ i, Fin.tail (q.pair i).real = (p.pair i).real
  paid : ∀ i, dist a (v ((q.pair i).real 0)) + (q.pair i).liability v ≤
    c i + (p.pair i).liability v
  add : q.movement = p.movement + c
  budget : ∑ i, c i ≤ 9 * tickCost a s

/-- The projected cost argument needs only the previous tuple of sites.
The controller may have consulted additional inputs for its decisions. -/
theorem Step.paid_push {p : Ensemble H v D n} {q : Ensemble H v D (n+1)}
    {a : X} {s : X → ℕ} {c : Fin D → ℝ} (t : Step p q a s c)
    (x : Fin n → X) (i : Fin D)
    (prior : cost v x (p.pair i).real + (p.pair i).liability v ≤ p.movement i) :
    cost v (push a x) (q.pair i).real + (q.pair i).liability v ≤ q.movement i := by
  have eq : (q.pair i).real = push ((q.pair i).real 0) (p.pair i).real := by
    rw [← t.past i]
    exact (Fin.cons_self_tail _).symm
  rw [eq, cost_push, t.add, Pi.add_apply]
  linarith [t.paid i]

variable [ScanOrder X] [ScanOrder L]

@[irreducible] def extend (p : Ensemble H v D n) (hd : 0 < D) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (bound : ∀ z, mass p.rows z + s z ≤ D * inventory v z) :
    Σ q c, Step p q a s c := by
  obtain ⟨S, c, w, g, m, cap, l⟩ := H.requestData hd p.good a s hs (inventory v) bound
  let pair (i) := Pairing.serveData v (p.pair i) a w i (p.rep i) (cap i)
  exact ⟨⟨S, g, fun i ↦ (pair i).val, fun i ↦ (pair i).property.1, p.movement+c⟩, c,
    w, m, cap, fun i ↦ (pair i).property.2.1, fun i ↦ (pair i).property.2.2, rfl, l⟩

/-- Fix the choice as a function of state and current service alone. -/
def advance (p : Ensemble H v D n) (hd : 0 < D) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (bound : ∀ z, mass p.rows z + s z ≤ D * inventory v z) :=
  (p.extend hd a s hs bound).1

end Ensemble

namespace Policy

variable {v : L → X} (P : Policy v D) (H : Levels X)

def bill : {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 0
  | _+1, y => bill (Fin.tail y) + tickCost (y 0) (P.service (Fin.tail y) (y 0))

abbrev At (x : Fin n → X) := {p : Ensemble H v D n // mass p.rows = P.load x}

def beginAt (x : Fin 0 → X) : P.At H x :=
  ⟨Ensemble.empty H v D, by rw [P.initial]; funext; simp [Ensemble.empty, mass]⟩

omit [DecidableEq L] in
theorem room (x : Fin n → X) (p : P.At H x) (a : X) (h : n+1 ≤ Fintype.card L) :
    ∀ z, mass p.val.rows z + P.service x a z ≤ D * inventory v z := by
  intro z
  rw [p.property, ← P.update x a h z]
  exact P.feasible _ h _

variable [ScanOrder X] [ScanOrder L]

def nextAt (x : Fin n → X) (p : P.At H x) (a : X) (h : n+1 ≤ Fintype.card L) :
    P.At H (push a x) := by
  refine ⟨p.val.advance P.positive a _ (P.total x a h) (P.room H x p a h), ?_⟩
  let t := (p.val.extend P.positive a _ (P.total x a h) (P.room H x p a h)).2.2
  funext z
  exact (t.exactLoad z).trans (by rw [p.property, P.update x a h])

def run : {n : ℕ} → (x : Fin n → X) → n ≤ Fintype.card L → P.At H x
  | 0, x, _ => P.beginAt H x
  | _+1, y, h =>
    let q := P.nextAt H (Fin.tail y) (run (Fin.tail y) (Nat.le_of_succ_le h)) (y 0) h
    ⟨q.val, q.property.trans (congrArg P.load (Fin.cons_self_tail y))⟩

/-- The mean integral occupancy is exactly the cumulative fractional service. -/
theorem average (x : Fin n → X) (h : n ≤ Fintype.card L) (z : X) :
    (∑ i, (D : ℝ)⁻¹ * ((P.run H x h).val.rows i z : ℝ)) = (P.load x z : ℝ) / D := by
  rw [← mul_sum, div_eq_inv_mul, ← congrFun (P.run H x h).property z]
  simp [mass]

theorem run_push (x : Fin n → X) (a : X) (h : n+1 ≤ Fintype.card L) :
    (P.run H (push a x) h).val =
      (P.nextAt H x (P.run H x (Nat.le_of_succ_le h)) a h).val := by
  rw [run]
  rfl

def step (x : Fin n → X) (a : X) (h : n+1 ≤ Fintype.card L) :
    Σ c, Ensemble.Step (P.run H x (Nat.le_of_succ_le h)).val
      (P.run H (push a x) h).val a (P.service x a) c := by
  rw [P.run_push]
  exact ((P.run H x (Nat.le_of_succ_le h)).val.extend P.positive a _ (P.total x a h)
    (P.room H x (P.run H x (Nat.le_of_succ_le h)) a h)).2

/-- A witness for replaying one ensemble transition from local movement
instructions. It excludes the initial uniform addition, which has zero cost. -/
def commands (x : Fin n → X) (a : X) (h : n+1 ≤ Fintype.card L) :
    let p := (P.run H x (Nat.le_of_succ_le h)).val
    let q := (P.run H (push a x) h).val
    {ts : List (Instruction D X) // ts.length ≤ (4 * H.top + 3) * D ∧
      ts.foldl Instruction.exec (some (addRequest p.rows a, p.movement)) =
        some (q.rows, q.movement)} := by
  obtain ⟨c, t⟩ := P.step H x a h
  obtain ⟨ts, l, r⟩ := t.walk.script
  exact ⟨ts, l, by rw [t.add]; exact r _⟩

def row (i : Fin D) : Rule X L where
  run x h := ((P.run H x h).val.pair i).real
  legal x h := ((P.run H x h).val.pair i).legal
  past x a h := (P.step H x a h).2.past i

def rounded : Algorithm X L where
  Coin := Fin D
  prob _ := (D : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hd : (D : ℝ) ≠ 0 := by exact_mod_cast P.positive.ne'
    simp [hd]
  draw := P.row H

/-- Amortization is pointwise in the row, before averaging. -/
theorem paid (x : Fin n → X) (h : n ≤ Fintype.card L) (i : Fin D) :
    cost v x ((P.run H x h).val.pair i).real +
      ((P.run H x h).val.pair i).liability v ≤ (P.run H x h).val.movement i := by
  induction x using Fin.consInduction with
  | elim0 =>
    simp [run, beginAt, Ensemble.empty, Pairing.liability, potential, cost]
  | cons a x ih =>
    obtain ⟨c, step⟩ := P.step H x a h
    exact step.paid_push x i (ih (Nat.le_of_succ_le h))

theorem movement_bound (x : Fin n → X) (h : n ≤ Fintype.card L) :
    ∑ i, (P.run H x h).val.movement i ≤ 9 * P.bill x := by
  induction x using Fin.consInduction with
  | elim0 => simp [run, beginAt, Ensemble.empty, bill]
  | cons a x ih =>
    obtain ⟨c, step⟩ := P.step H x a h
    rw [bill]
    simp only [Fin.tail_cons, Fin.cons_zero, step.add, Pi.add_apply, sum_add_distrib]
    rw [mul_add]
    exact add_le_add (ih (Nat.le_of_succ_le h)) step.budget

/-- The sum of tick costs divided by D is fractional cost. -/
def fractional (x : Fin n → X) : ℝ := P.bill x / D

/-- A uniform selected row pays at most nine times the fractional service on an arrival. -/
theorem expected_step (x : Fin n → X) (a : X) (h : n+1 ≤ Fintype.card L) :
    ∃ c, Nonempty (Ensemble.Step (P.run H x (Nat.le_of_succ_le h)).val
        (P.run H (push a x) h).val a (P.service x a) c) ∧
      (∑ i, (D : ℝ)⁻¹ * c i) ≤ 9 * (tickCost a (P.service x a) / D) := by
  obtain ⟨c, s⟩ := P.step H x a h
  refine ⟨c, ⟨s⟩, ?_⟩
  rw [← mul_sum, ← mul_div_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left s.budget (by positivity)

/-- Uniform expected cumulative movement, with the same row across all arrivals. -/
theorem expected_movement (x : Fin n → X) (h : n ≤ Fintype.card L) :
    (∑ i, (D : ℝ)⁻¹ * (P.run H x h).val.movement i) ≤ 9 * P.fractional x := by
  rw [← mul_sum, fractional, ← mul_div_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (P.movement_bound H x h) (by positivity)

/-- A single finite lottery of irrevocable rules for all feasible histories. -/
theorem expected_cost (x : Fin n → X) (h : n ≤ Fintype.card L) :
    (P.rounded H).mean (fun r ↦ cost v x (r.run x h)) ≤ 9 * P.fractional x := by
  refine le_trans ?_ (P.expected_movement H x h)
  apply sum_le_sum
  intro i _
  have z : 0 ≤ ((P.run H x h).val.pair i).liability v := potential_nonneg _ _ _
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right z).trans (P.paid H x h i))
    (show 0 ≤ (D : ℝ)⁻¹ by positivity)

end Policy
end OnlineMetricMatching.PathAllocation
