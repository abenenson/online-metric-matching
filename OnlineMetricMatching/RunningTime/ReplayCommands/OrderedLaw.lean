module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ZeroOrder
public import OnlineMetricMatching.RunningTime.UniformCoins.ReplayLaw

/-!
# Tape laws for the ranked zero-budget branch

Replacing a zero-budget rule by a fixed order is measurable. Any two
points in such a component coincide. Consequently its entire cost
function vanishes, preserving the local integral inequality.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Local MeasureTheory
open scoped Classical

variable {k T : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X}
    {F : Tape T → Family v} {C : ℝ}

lemma ObservableComponents.ordered (h : ObservableComponents F) :
    ObservableComponents (Doubling.ordered ∘ F) := by
  intro b c n x hn i j
  by_cases hz : b.val = 0
  · simp only [comp_apply,Doubling.ordered,ite_eq_left hz]
    exact MeasurableSet.const _
  simpa only [comp_apply,Doubling.ordered,ite_eq_right hz] using h b c x hn i j

lemma Marginals.ordered [Finite X] (h : Marginals F C) :
    Marginals (Doubling.ordered ∘ F) C := by
  intro b c n x hn
  by_cases hz : b.val = 0
  · let _ := Fintype.ofFinite X
    have hz' (a : Fin n → Index v c) : cost (supply v c) x a = 0 := by
      apply sum_eq_zero
      intro i _
      apply dist_eq_zero.mpr
      apply Cell.ext_point
      apply dist_eq_zero.mp
      have hd := component_diameter (current_nonneg b)
        ((x i).inside.trans (supply v c (a i)).inside.symm)
      conv_rhs at hd => rw [hz,mul_zero]
      exact le_antisymm hd dist_nonneg
    simpa only [hz'] using h b c x hn
  simpa only [comp_apply,Doubling.ordered,ite_eq_right hz] using h b c x hn

end OnlineMetricMatching.RunningTime.Doubling
