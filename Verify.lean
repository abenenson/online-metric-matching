import OnlineMetricMatching
import Lean.Util.CollectAxioms

/-!
# Using the online matching theorem

This client checks the cost and time statements, fixes the named program
for rational replay and keeps the earlier guarantees and examples. The default build checks the dependencies of every library
declaration, including private and compiler-generated declarations.
-/

open OnlineMetricMatching

/-! ## Cost, time and rational replay -/

#check PathAllocation.matchingBound

/-- info: 'OnlineMetricMatching.PathAllocation.matchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.matchingBound

#check PathAllocation.matchingBoundExplicit

/-- info: 'OnlineMetricMatching.PathAllocation.matchingBoundExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.matchingBoundExplicit

#check PathAllocation.polynomialMatchingBound

/-- info: 'OnlineMetricMatching.PathAllocation.polynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.polynomialMatchingBound

#check PathAllocation.polynomialMatchingBoundExplicit

/-- info: 'OnlineMetricMatching.PathAllocation.polynomialMatchingBoundExplicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.polynomialMatchingBoundExplicit

#check PathAllocation.bitProgramBound

/-- info: 'OnlineMetricMatching.PathAllocation.bitProgramBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.bitProgramBound

#check PathAllocation.rationalProgramBound

/-- info: 'OnlineMetricMatching.PathAllocation.rationalProgramBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathAllocation.rationalProgramBound

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
    ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
      Competitive v p (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ (13 : ℕ)) :=
  PathAllocation.matchingBound

example :
    ∃ (P : RunningTime.Program) (A d : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
        RunningTime.Solves P v (A * (k+1)^d)
          (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ (13 : ℕ)) :=
  PathAllocation.polynomialMatchingBound

namespace ProgramExample

open OnlineMetricMatching.PathAllocation OnlineMetricMatching.RunningTime BitTrace
open scoped BigOperators

/-- Fix the program before asking for the complete rational guarantee. -/
def joint (P : Program) : Prop :=
  ∃ (A d : ℕ) (C : ℝ), 0 < C ∧ ∃ B e B' e' : ℕ,
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
      let T := A * (k + 1)^d
      let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ (13 : ℕ)
      Solves P v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
        (∀ w, Realizes P v (FairTape.embed w) (R w)) ∧
        (∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
          (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) (b : ℕ),
          FitsInput b v x → ∀ w,
            let L := B * (k + b + 1)^e
            let W := historyWidth P k T L b
            let a := fun i ↦ ((R w).run x hn i).val
            ∃ s, History L P v (FairTape.embed w) x s a ∧ s.ticks ≤ T ∧
              P.run v (FairTape.embed w) x = some (s, a) ∧
              PricedHistory L b W P v w x s a (s.ticks * tickPrice W) ∧
              s.ticks * tickPrice W ≤ B' * (k + b + 1)^e' ∧
              ∀ (copies : Fin k → Fin k → ℚ) (rows : Fin n → Fin k → ℚ),
                (∀ i j, (copies i j : ℝ) = dist (v i) (v j)) →
                (∀ i j, (rows i j : ℝ) = dist (x i) (v j)) →
                (∀ i j, RatHeight b (copies i j)) → (∀ i j, RatHeight b (rows i j)) →
                ∃ r : RationalMachine.State,
                  RationalMachine.program P copies w rows = some (r, a) ∧ r.toReal = s

example : ∃ P : Program, joint P := PathAllocation.rationalProgramBound

/-- Specialize the joint statement to the program in the two-tape theorem. -/
theorem named : joint ArrayTime.program := by
  obtain ⟨A,d,C,pos,ok⟩ := PathAllocation.polynomialMatchingBoundExplicit
  obtain ⟨H, hp, hist⟩ := ArrayPolicy.driverHistory_clean
    (d := ArrayTime.depth) ArrayTime.large ArrayTime.budget_poly
    ArrayTableBound.A_poly ArrayCleanPacket.goodChecks ArrayCleanPacket.regular ArrayTime.depth_spec
  obtain ⟨U,g,cap⟩ := hp
  have poly : RAM.Poly (fun z ↦ U * (z + A * (z+1)^d + 1)^g) := by
    repeat' first | exact RAM.Poly.input | apply RAM.Poly.const | apply RAM.Poly.add |
      apply RAM.Poly.mul | apply RAM.Poly.pow
  obtain ⟨B,e,hB⟩ := poly
  obtain ⟨D,f,bill⟩ := PricedHistory.polynomial ArrayTime.program A d B e
  refine ⟨A,d,C,pos,B,e,D,f,?_⟩
  intro Y _ m hm v t q
  obtain ⟨sol,r,run,avg⟩ := ok Y m hm v
  refine ⟨sol,r,run,avg,?_⟩
  intro j x h b fit w L W a
  obtain ⟨s,hs,ht⟩ := run w x h
  have enough : (m+1)^29 ≤ t :=
    driver_tape_le (d := 29) (a := 40)
      (response := Doubling.respondCmd ArrayTime.policy) sol
  have ht' : H (m + b + t) ≤ L := by
    refine (cap _).trans (le_trans ?_ (hB (m+b)))
    dsimp only [t]
    gcongr
    exact Nat.le_add_right m b
  have proof : History L ArrayTime.program v (FairTape.embed w) x s a :=
    (hist Y m t hm enough v j x h b fit w s a hs ht).mono ht'
  have hj : j ≤ m := by simpa only [Fintype.card_fin] using h
  obtain ⟨paid,lim⟩ := bill Y m b j v x w s a proof fit hj ht
  refine ⟨s,proof,ht,hs,paid,lim,?_⟩
  intro u z hu hz _ _
  exact RationalMachine.replay_history proof hu hz

/-- info: 'ProgramExample.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named

end ProgramExample

/-! ## Earlier guarantees for arbitrary metric spaces -/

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

/-! ## Two labeled copies with the earlier ratio -/

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X]
    (v : Fin 2 → X), ∃ p : Algorithm X (Fin 2),
      Competitive v p (C * (10 + Real.log 2) ^ (4 / 3 : ℝ) *
        (1 + Real.log (10 + Real.log 2)) ^ 11) := by
  obtain ⟨C, hC, bound⟩ := EveryMetric.matchingBound
  exact ⟨C, hC, fun X _ v ↦ bound X 2 (by decide) v⟩

/-! ## Two labeled copies with the current ratio -/

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X]
    (v : Fin 2 → X), ∃ p : Algorithm X (Fin 2),
      Competitive v p (C * (10 + Real.log 2) *
        (1 + Real.log (10 + Real.log 2)) ^ (13 : ℕ)) := by
  obtain ⟨C, hC, bound⟩ := PathAllocation.matchingBound
  exact ⟨C, hC, fun X _ v ↦ bound X 2 (by decide) v⟩
