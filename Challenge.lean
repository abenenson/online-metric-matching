module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Online matching over Mathlib

Version 2.0.0 compares two guarantees with leading logarithmic exponent one
on every metric space. The first gives a finite lottery for each placement.
The second gives one polynomial-time exact real RAM program on real tapes.
Version 1.0.0 compared the two exponent-4/3 statements in `EveryMetric`.
The fair-word and rational replay guarantees remain in the library.

Each intentional `sorry` marks one proof supplied by the library.
No proof module imports this file.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

variable {X Y S : Type} {n : ℕ}

/-- Extend a chronological prefix by its newest entry. -/
abbrev push {α : Type} (y : α) (x : Fin n → α) : Fin (n + 1) → α := Fin.cons y x

/-- A deterministic irrevocable assignment on all admissible histories.
The empty server set only requires a response to the empty history. -/
structure Rule (X S : Type) [Fintype S] where
  run : ∀ {n : ℕ}, (Fin n → X) → n ≤ Fintype.card S → Fin n → S
  legal : ∀ {n : ℕ} (x : Fin n → X) h, Injective (run x h)
  past : ∀ {n : ℕ} (x : Fin n → X) (y : X) h,
    Fin.tail (run (push y x) h) = run x (Nat.le_of_succ_le h)

/-- A finite lottery with arbitrary real probabilities. -/
structure Lottery (α : Type) where
  Coin : Type
  [finite : Fintype Coin]
  prob : Coin → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  draw : Coin → α

attribute [instance] Lottery.finite

/-- Expectation under a lottery. -/
def Lottery.mean {α : Type} (p : Lottery α) (f : α → ℝ) : ℝ :=
  ∑ i, p.prob i * f (p.draw i)

/-- Randomized integral online assignment. -/
abbrev Algorithm (X S : Type) [Fintype S] := Lottery (Rule X S)

variable [MetricSpace X] {v : S → X} {x : Fin n → X} {a : Fin n → S}

/-- Ordinary matching cost. -/
def cost (v : S → X) (x : Fin n → X) (a : Fin n → S) : ℝ :=
  ∑ r, dist (x r) (v (a r))

/-- Offline optimum. Only queried for feasible lengths. -/
def opt (v : S → X) (x : Fin n → X) : ℝ :=
  sInf (cost v x '' {a : Fin n → S | Injective a})

variable [Fintype S]

/-- Expected total cost on one fixed history. -/
def expected (v : S → X) (p : Algorithm X S) (x : Fin n → X)
    (h : n ≤ Fintype.card S) : ℝ :=
  p.mean fun r ↦ cost v x (r.run x h)

/-- The same algorithm must work on every feasible sequence. -/
def Competitive (v : S → X) (p : Algorithm X S) (R : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S), expected v p x h ≤ R * opt v x

end OnlineMetricMatching

namespace OnlineMetricMatching.RunningTime

/-!
Exact real arithmetic and comparisons have unit cost.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.
Setup runs once and response runs once per arrival. Natural cell 0 starts
with k and holds the emitted label after each response. A failed instruction
returns `none`. Success is required on every tape. The tape length T also
bounds the total number of steps for setup and all arrivals together.
-/

/-- Destination first. For indirect access the pointer is in the natural bank. -/
inductive Op where
  | zero (d : ℕ)
  | succ (d a : ℕ)
  | pred (d a : ℕ)
  | copyN (d a : ℕ)
  | copyR (d a : ℕ)
  | cast (d a : ℕ)
  | log (d a : ℕ)
  | exp (d a : ℕ)
  | loadN (d a : ℕ)
  | loadR (d a : ℕ)
  | storeN (d a : ℕ)
  | storeR (d a : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | sites (d a b : ℕ)
  | request (d a : ℕ)
  | draw (d : ℕ)

inductive Test where
  | natLE (a b : ℕ)
  | realLE (a b : ℕ)

inductive Cmd where
  | op (o : Op)
  | seq (first second : Cmd)
  | branch (test : Test) (yes no : Cmd)
  | loop (count : ℕ) (body : Cmd)

structure Program where
  setup : Cmd
  respond : Cmd

structure State where
  nat : ℕ → ℕ
  real : ℕ → ℝ
  ticks : ℕ
  draws : ℕ
  remaining : ℕ

def State.tick (s : State) := { s with ticks := s.ticks + 1 }
def State.putN (s : State) (d x : ℕ) := { s with nat := Function.update s.nat d x }
def State.putR (s : State) (d : ℕ) (x : ℝ) := { s with real := Function.update s.real d x }

abbrev Tape (T : ℕ) := Fin T → ℝ

/-- Read-only ports, supplied by the driver. They are never program data. -/
structure Ports (k T : ℕ) where
  sites : Fin k → Fin k → ℝ
  current : Option (Fin k → ℝ)
  tape : Tape T

variable {k T : ℕ}

def Test.holds (s : State) : Test → Prop
  | .natLE a b => s.nat a ≤ s.nat b
  | .realLE a b => s.real a ≤ s.real b

/-- The caller charges dispatch. Only the two query instructions access the metric. -/
def Op.apply (p : Ports k T) (s : State) : Op → Option State
  | .zero d => some (s.putN d 0)
  | .succ d a => some (s.putN d (s.nat a + 1))
  | .pred d a => some (s.putN d (s.nat a - 1))
  | .copyN d a => some (s.putN d (s.nat a))
  | .copyR d a => some (s.putR d (s.real a))
  | .cast d a => some (s.putR d (s.nat a))
  | .loadN d a => some (s.putN d (s.nat (s.nat a)))
  | .loadR d a => some (s.putR d (s.real (s.nat a)))
  | .storeN d a => some (s.putN (s.nat d) (s.nat a))
  | .storeR d a => some (s.putR (s.nat d) (s.real a))
  | .add d a b => some (s.putR d (s.real a + s.real b))
  | .sub d a b => some (s.putR d (s.real a - s.real b))
  | .mul d a b => some (s.putR d (s.real a * s.real b))
  | .div d a b =>
    if s.real b = 0 then none else some (s.putR d (s.real a / s.real b))
  | .log d a => if 0 < s.real a then some (s.putR d (Real.log (s.real a))) else none
  | .exp d a => some (s.putR d (Real.exp (s.real a)))
  | .sites d a b =>
    if i : s.nat a < k then
      if j : s.nat b < k then some (s.putR d (p.sites ⟨_, i⟩ ⟨_, j⟩)) else none
    else none
  | .request d a => do
    let q ← p.current
    if i : s.nat a < k then
      if 0 < s.remaining then
        some { s.putR d (q ⟨_, i⟩) with remaining := s.remaining - 1 }
      else none
    else none
  | .draw d =>
    if i : s.draws < T then
      some { s.putR d (max 0 (min 1 (p.tape ⟨_, i⟩))) with draws := s.draws + 1 }
    else none

/-- One dispatch per iteration. Only the interpreter supplies the body. -/
def iterations (body : State → Option State) : ℕ → State → Option State
  | 0, s => some s
  | n + 1, s => (body s.tick).bind (iterations body n)

open scoped Classical in
def Cmd.run (p : Ports k T) : Cmd → State → Option State
  | .op o, s => o.apply p s.tick
  | .seq a b, s => (a.run p s.tick).bind (b.run p)
  | .branch t a b, s => if t.holds s then a.run p s.tick else b.run p s.tick
  | .loop i a, s => iterations (a.run p) (s.nat i) s.tick

open MeasureTheory

def uniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- The product contains enough independent uniforms for any run within budget. -/
def tapeLaw (T : ℕ) : Measure (Tape T) := Measure.pi (fun _ : Fin T ↦ uniform)

variable {X : Type} [MetricSpace X] {k T n : ℕ}

def initial (k : ℕ) : State where
  nat := Function.update (fun _ ↦ 0) 0 k
  real := fun _ ↦ 0
  ticks := 1
  draws := 0
  remaining := 0

/-- The current request supplies a distance port only for this invocation.
Each arrival pays for receipt and label output, in addition to the program. -/
def Program.arrive (P : Program) (v : Fin k → X) (ω : Tape T) (x : X)
    (s : State) : Option State := do
  let p : Ports k T := ⟨fun i j ↦ dist (v i) (v j), some (fun i ↦ dist x (v i)), ω⟩
  let t ← P.respond.run p { s.tick with remaining := k }
  return t.tick

/-- Histories in the library put the newest request first. Recursion runs the
older prefix first. Only the state, never the stored transcript, enters response. -/
def Program.run (P : Program) (v : Fin k → X) (ω : Tape T) :
    {n : ℕ} → (Fin n → X) → Option (State × (Fin n → ℕ))
  | 0, _ => do
    let s ← P.setup.run ⟨fun i j ↦ dist (v i) (v j), none, ω⟩ (initial k)
    return (s, Fin.elim0)
  | _ + 1, x => do
    let (s, a) ← P.run v ω (Fin.tail x)
    let t ← P.arrive v ω (x 0) s
    return (t, Fin.cons (t.nat 0) a)

/-- Total worst-case time, including initialization and the empty history.
The equation checks the entire transcript, including range and no reuse via R. -/
def Realizes (P : Program) (v : Fin k → X) (ω : Tape T) (R : Rule X (Fin k)) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)),
    ∃ s : State, P.run v ω x = some (s, fun i ↦ (R.run x h i).val) ∧ s.ticks ≤ T

/-- The output table is measurable coordinate by coordinate. Explicit
integrability prevents the default value of an undefined integral from
certifying a cost bound. Only the draws, never the instance, are averaged. -/
def Solves (P : Program) (v : Fin k → X) (T : ℕ) (ratio : ℝ) : Prop :=
  ∃ R : Tape T → Rule X (Fin k),
    (∀ ω, Realizes P v ω (R ω)) ∧
    ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)),
      (∀ i, Measurable fun ω ↦ ((R ω).run x h i).val) ∧
      Integrable (fun ω ↦ cost v x ((R ω).run x h)) (tapeLaw T) ∧
      (∫ ω, cost v x ((R ω).run x h) ∂tapeLaw T) ≤ ratio * opt v x

end OnlineMetricMatching.RunningTime

namespace OnlineMetricMatching.PathAllocation

open RunningTime

/-- Shared log-log exponent for the cost and program guarantees. -/
abbrev logLogPower : ℕ := 13

/-- Expected cost for every fixed feasible history, including zero optimum. -/
def MatchingBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
    ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
      Competitive v p (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower)

/-- A single exact real RAM program with a uniform polynomial step bound. -/
def PolynomialMatchingBound : Prop :=
  ∃ (P : Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower)

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem matchingBoundExplicit :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)),
          expected v p x h ≤
            C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower * opt v x := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem polynomialMatchingBound : PolynomialMatchingBound := by
  sorry

end OnlineMetricMatching.PathAllocation
