module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitAudit
public import OnlineMetricMatching.RunningTime.ReplayCommands.Service

/-!
# Local audit contracts for component service

`ScaleOK` covers the matrix computation at one positive scale. `PolicyOK`
checks the policy on its physical inputs. The ordinary `PolicySpec` supplies
the time bound and the answers independently.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitAudit

open RunningTime RunningTime.RAM RunningTime.Doubling RunningTime.Doubling.Code Local
open scoped Classical

variable {k T : ℕ} {p : Ports k T} {X : Type} [MetricSpace X]

/-- The checked form of `scaleMatrix_spec` at scale `H`. -/
def ScaleOK (C : Spec p) (v : Fin k → X) (H : ℝ) : Prop :=
  ∀ {L : Layout} {h : Heap} {c : Local.Part X H} {e : Numbering v c},
    Vecs L k h → k*k ≤ L.width → Global h v → Copies h e →
    h.r 64 = H → 0 < H → 1 ≤ k → h.n 3 = 1 → h.r 95 = 0 →
    C.Runs L scaleMatrix h (matrixTime L k)
      (fun t ↦ Frame h t loopReg (Single 87) ∧ Doubling.Matrix t e)

/-- Audit each invocation permitted by the positive-budget policy interface. -/
def PolicyOK (C : Spec p) (v : Fin k → X) (policy : Cmd) (d a : ℕ) : Prop :=
  ∀ (b : Budgets v), 0 < b.val → ∀ (c : Local.Part X b.val) (e : Numbering v c),
    0 < Fintype.card (Index v c) → ∀ {n : ℕ} (x : Fin n → Point (Fin k) c),
      n ≤ Fintype.card (Index v c) → ∀ (s : State), PolicyInput d a p.tape e x s →
        C.Audit policy s

end OnlineMetricMatching.PathAllocation.BitAudit
