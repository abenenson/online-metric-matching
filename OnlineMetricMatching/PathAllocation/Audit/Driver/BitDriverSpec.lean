module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitGrid
public import OnlineMetricMatching.PathAllocation.Audit.History.BitProgram
public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseBound
public import OnlineMetricMatching.RunningTime.Commands.Driver

/-!
# Local hypotheses for bounded driver histories

`Family` fixes one component family for each placement and word. `Step`
audits a single response from the persistent state of the preceding prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitDriver

open RunningTime RunningTime.Doubling RunningTime.RAM

/-- The policy implements one family on all current-request ports. -/
def Family (policy : Cmd) (clock : ℕ → ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Finite Y] (k T : ℕ) (v : Fin k → Y),
    1 ≤ k → (k + 1)^29 ≤ T → ∀ w : Fin T → Fin 2,
      ∃ f : Doubling.Family (sites v), ∀ y : Y,
        PolicySpec (request v (FairTape.embed w) y) policy f 29 40 (clock k)

/-- A single response uses the grid at the new phase budget. The persistent
state precedes receipt. The audit itself starts after receipt and only needs
to certify successful executions ending within the tape clock. -/
def Step (policy : Cmd) (clock height : ℕ → ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Finite Y] (k T : ℕ) (v : Fin k → Y) (hk : 1 ≤ k),
    (k + 1)^29 ≤ T → ∀ (w : Fin T → Fin 2) (f : Doubling.Family (sites v))
      (b n : ℕ) (x : Fin n → Y) (y : Y) (h : n + 1 ≤ Fintype.card (Fin k)),
      let p := request v (FairTape.embed w) y
      let L := inputBits (k + b)
      PolicySpec p policy f 29 40 (clock k) →
      ∀ (q : ℕ) (g : BitGrid.Grid p q L T (height (k + b + T))),
        PhaseGrid q L (sites v) (Doubling.budget (sites v) (nearest v hk ∘ push y x)) →
        ∀ s : State, Persistent v hk f 29 40 (FairTape.embed w) x (Nat.le_of_succ_le h) s →
          g.spec.Audit (respondCmd policy) { s.tick with remaining := k }

end OnlineMetricMatching.PathAllocation.BitDriver
