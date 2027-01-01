module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayPolicy
public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgram
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayWatch

/-!
# Contracts for the two chronological passes

`Passes` specifies one service on either tape draw. `MarkerOK` checks the
intervening command on the auxiliary transcript. `Checks` uses the same
inputs and arbitrary initial memory as `ArrayPolicy.Large`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPassSpec

open LocalArrays TwoPass
open ArrayPolicy (sigma)
open scoped Classical

/-- A pass consumes the marks present at entry and returns the numbered copies
of the corresponding sampled service in chronological order. -/
def Passes (Q : ℕ → ScalarChecks) (pass : Fin 2 → Stmt) (cost : ℕ → ℕ) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T), SampleParameters.Bounds k →
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
      (v : S → X) (hv : Function.Surjective v), 1 ≤ Fintype.card S →
      ∀ (hs : Fintype.card S ≤ k), Geometry X k →
      ∀ (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X),
        (∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k^2) →
        ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
          (u : Input), u.Describes v f k ω x → ∀ (a : Mem) (b : ℕ), cost k ≤ b →
          ∀ (r : Fin 2) (marks : Fin n → ℝ), TwoPass.Valid k marks →
            (∀ i : Fin n, marks i = ArrayGameInput.markAt u a r i.rev.val) →
            (pass r).Safe u b a ∧ (pass r).checks (Q k) u a ∧
              ∀ i : Fin n, ((pass r).run u a).nat (2*(8+i.rev.val)+1) =
                (f (((sigma hk v hv f D)
                  (FiniteCoins.draw hk ((Fintype.card_le_of_surjective v hv).trans hs)
                    (FiniteCoins.levels_le hk) ht (ArraySites.enum f hv) ω r)).run
                      (TwoPass.marked x marks) hn i)).val

/-- Scalar checks for a command on every input of the large-component interface. -/
def Checks (Q : ℕ → ScalarChecks) (cmd : Stmt) (budget : ℕ → ℕ) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k) (_ht : (k+1)^29 ≤ T), SampleParameters.Bounds k →
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
      (v : S → X) (_hv : Function.Surjective v), 1 ≤ Fintype.card S →
      ∀ (_hs : Fintype.card S ≤ k), Geometry X k →
      ∀ (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X),
        (∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k^2) →
        ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (_hn : n ≤ Fintype.card S)
          (u : Input), u.Describes v f k ω x → ∀ (a : Mem) (b : ℕ), budget k ≤ b →
          cmd.checks (Q k) u a

/-- The marker is checked on any memory carrying the chronological copy codes
of an auxiliary assignment, with its own address and loop budget. -/
def MarkerOK (Q : ℕ → ScalarChecks) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k) (_ht : (k+1)^29 ≤ T), SampleParameters.Bounds k →
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
      (v : S → X) (_hv : Function.Surjective v), 1 ≤ Fintype.card S →
      ∀ (_hs : Fintype.card S ≤ k), Geometry X k →
      ∀ (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X),
        (∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k^2) →
        ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (_hn : n ≤ Fintype.card S)
          (u : Input), u.Describes v f k ω x → ∀ (m : Mem) (b : ℕ),
          ArrayMarkProgram.budget k ≤ b → ∀ a : Fin n → S,
          (∀ i : Fin n, m.nat (2*(8+i.val)+1) = (f (a i.rev)).val) →
          ArrayMarkProgram.program.checks (Q k) u m

/-- Compute auxiliary labels, replace them by real marks, then serve. -/
def command (pass : Fin 2 → Stmt) : Stmt :=
  (pass 0).seq (ArrayMarkProgram.program.seq (pass 1))

/-- Both passes reuse the same address and loop bound. -/
def budget (cost : ℕ → ℕ) (k : ℕ) : ℕ := cost k + ArrayMarkProgram.budget k

end OnlineMetricMatching.PathAllocation.ArrayPassSpec
