module

public import OnlineMetricMatching.RunningTime.Machine
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The uniform polynomial-time cost statement

One program and one polynomial precede the input quantifiers. A tape determines
one rule on all histories. The rule is a specification of the actual output
labels, never an input to the machine. The online driver alone has access to
points, and the integral is taken after fixing the complete request history.

`PolynomialMatchingBound` states the finite-space result. The same program
and constants work in every metric space by `EveryMetric.polynomialMatchingBound`.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime

open MeasureTheory

def uniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

/-- The product contains enough independent uniforms for any run within budget. -/
def tapeLaw (T : ℕ) : Measure (Tape T) := Measure.pi (fun _ : Fin T ↦ uniform)

instance (T : ℕ) : IsProbabilityMeasure (tapeLaw T) := by
  unfold tapeLaw
  infer_instance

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

/-- A realized rule assigns a different copy to each request. -/
lemma Realizes.no_reuse {P : Program} {v : Fin k → X} {ω : Tape T} {R : Rule X (Fin k)}
    (_hr : Realizes P v ω R) (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
    Function.Injective (R.run x h) := R.legal x h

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

/-- Uniform time and cost guarantee proved by `polynomialMatchingBound` in
`PolynomialTime.lean`. A single monomial in k + 1 dominates any fixed polynomial. -/
def PolynomialMatchingBound : Prop :=
  ∃ (P : Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] [Finite X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) ^ (4 / 3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11)

end OnlineMetricMatching.RunningTime
