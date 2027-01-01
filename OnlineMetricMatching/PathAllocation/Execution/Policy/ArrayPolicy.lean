module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayPolicyLarge
public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayPolicyCommand
public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicy

/-!
# Both targets from one virtual transcript command

The exact component rule, all initial sizes, and the clock for the common
program are fixed here. The only missing algorithmic input is a program for
`Large` with a polynomial address and loop bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPolicy

open LocalArrays TwoPass TapePolicy
open scoped Classical

open RunningTime.RAM

variable {c : Stmt} {B : ℕ → ℕ}

/-- The same compiled policy and clock work at every global size, for every
numbering and every tape. The analytic bounds apply only above the cutoff. -/
theorem implementation (h : Large c B) :
    Implementation cutoff 12 EngineSupply.constant (policy c) (clock c B) := by
  intro k T hk ht X S _ _ _ v hv hm hs g f
  split
  · rename_i smallSize
    apply plays (G := fun _ ↦ chronological X f) hs
    intro ω n x hn u d
    rw [ite_eq_right (not_le.mpr smallSize)]
    exact ordered_spec f x hn hs d.rows (Nat.le_add_left _ _)
  · rename_i largeSize
    have ge := le_of_not_gt largeSize
    have bounds := cutoff_spec ge
    let : Nonempty X := (Fintype.card_pos_iff.mp hm).map v
    obtain ⟨D, hd, hb, _⟩ := CostBridge.rounded_siteMetric hk g
    let sites := ArraySites.enum f hv
    let σ := sigma hk v hv f D
    let M := marker hk v f
    have hx := (Fintype.card_le_of_surjective v hv).trans hs
    refine ⟨sites, σ, M, estimates hk v hv f D g bounds hm hs hd hb, ?_⟩
    apply plays (G := virtualRule hk hx ht sites σ M) hs
    intro ω n x hn u d
    rw [ite_eq_left ge]
    intro a
    exact h k T hk ht bounds v hv hm hs g f D hd hb ω x hn u d a (budget B k)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- Conditional cost and uniform polynomial running time, in the original model. -/
theorem bounds (h : Large c B) (hp : Poly B) :
    MatchingBound ∧ PolynomialMatchingBound :=
  TapePolicy.bounds (clock_poly c hp)
    ((by norm_num : (0 : ℝ) ≤ 4).trans EngineSupply.four_le_constant) (implementation h)

end OnlineMetricMatching.PathAllocation.ArrayPolicy
