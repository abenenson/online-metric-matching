import OnlineMetricMatching
import Lean.Util.CollectAxioms

/-!
# Using the online matching theorem

A client of the public import checks the uniform program and finite lottery
statements on arbitrary metric spaces, the finite-space estimates and the
two-copy example. The default build checks the dependencies of every library
declaration, including private and compiler-generated declarations.
-/

open OnlineMetricMatching

#check EveryMetric.polynomialMatchingBound

example : ∃ (P : RunningTime.Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, RunningTime.Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) ^ (4 / 3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11) :=
  EveryMetric.polynomialMatchingBound

/-- info: 'OnlineMetricMatching.EveryMetric.polynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EveryMetric.polynomialMatchingBound

#check EveryMetric.matchingBound

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        Competitive v p (C * (10 + Real.log k) ^ (4 / 3 : ℝ) *
          (1 + Real.log (10 + Real.log k)) ^ 11) :=
  EveryMetric.matchingBound

/-- info: 'OnlineMetricMatching.EveryMetric.matchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EveryMetric.matchingBound

/-! ## Finite-space results -/

#check RunningTime.polynomialMatchingBound
#check matchingBound_4_3
#check matchingBound_4_3_explicit

example : ∃ (P : RunningTime.Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] [Finite X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, RunningTime.Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) ^ (4 / 3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11) :=
  RunningTime.polynomialMatchingBound

/-- info: 'OnlineMetricMatching.RunningTime.polynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RunningTime.polynomialMatchingBound

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] [Finite X]
    (k : ℕ), 1 ≤ k → ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
      Competitive v p (C * (10 + Real.log k) ^ (4 / 3 : ℝ) *
        (1 + Real.log (10 + Real.log k)) ^ C) :=
  matchingBound_4_3

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] [Finite X]
    (k : ℕ), 1 ≤ k → ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
      Competitive v p (C * (10 + Real.log k) ^ (4 / 3 : ℝ) *
        (1 + Real.log (10 + Real.log k)) ^ 11) :=
  matchingBound_4_3_explicit

/-- info: 'OnlineMetricMatching.matchingBound_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchingBound_4_3

/-- info: 'OnlineMetricMatching.matchingBound_4_3_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchingBound_4_3_explicit

/-! ## Checking the library -/

section
open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let check := fun (n : Name) => do
    unless (env.find? n).isSome do throwError "Missing constant {n}"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    return axioms
  for mod in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleData.size] do
    if mod.getRoot != `OnlineMetricMatching then continue
    for info in data.constants do
      let n := info.name
      if info.isAxiom then throwError "Unexpected postulate {n}"
      discard <| check n
      -- Generated equation lemmas can occur in several modules under the same name.
      -- Also check the dependencies of any body shadowed in the merged environment.
      if (env.getModuleIdxFor? n).map (·.toNat) != some i then
        for dep in info.getUsedConstantsAsSet do
          discard <| check dep
end

/-! ## Two labeled copies -/

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X]
    (v : Fin 2 → X), ∃ p : Algorithm X (Fin 2),
      Competitive v p (C * (10 + Real.log 2) ^ (4 / 3 : ℝ) *
        (1 + Real.log (10 + Real.log 2)) ^ 11) := by
  obtain ⟨C, hC, bound⟩ := EveryMetric.matchingBound
  exact ⟨C, hC, fun X _ v ↦ bound X 2 (by decide) v⟩
