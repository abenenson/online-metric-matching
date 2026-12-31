module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Policy
public import Mathlib.Data.Fintype.Sort

/-!
# Serving identical sites by rank

At zero budget the replay uses increasing copy numbers. This is a
legal policy for every tape and its replay has exactly the same cost
on affordable prefixes as any other local policy. At positive budgets
the original policy is retained.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Local
open scoped Classical

variable {k T n : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X}

def orderedRule (Y S : Type) [LinearOrder S] [Fintype S] : Rule Y S where
  run _ h i := monoEquivOfFin S rfl (i.rev.castLE h)
  legal _ _ := (monoEquivOfFin _ rfl).injective.comp
    ((Fin.castLE_injective _).comp Fin.rev_injective)
  past _ _ _ := by
    funext i
    apply congrArg (monoEquivOfFin _ rfl)
    apply Fin.ext
    simp [Fin.rev_succ]

def ordered (f : Family v) : Family v :=
  fun b c ↦ if b.val = 0 then orderedRule _ _ else f b c

theorem zeroOrder_ordered (f : Family v) : ZeroOrder (ordered f) := by
  intro b hb c e n x hn r
  have he : e = (monoEquivOfFin (Index v c) rfl).symm := Subsingleton.elim _ _
  simp [ordered,hb,orderedRule,he]

theorem PolicySpec.ordered {p : Ports k T} {policy : Cmd} {f : Family v} {d a B : ℕ}
    (h : PolicySpec p policy f d a B) : PolicySpec p policy (ordered f) d a B := by
  intro b hb c e hc n x hn s hs
  simpa only [Doubling.ordered,ite_eq_right hb.ne'] using h b hb c e hc x hn s hs

theorem ordered_cost [Fintype X] (f : Family v) (x : Fin n → X)
    (hn : n ≤ Fintype.card (Fin k)) :
    cost v x ((replay (ordered f)).play x hn) = cost v x ((replay f).play x hn) := by
  by_cases hz : budget v x = 0
  · exact sum_congr rfl fun i _ ↦ congrArg (dist (x i))
      ((zero_local _ x hn hz i).trans (zero_local _ x hn hz i).symm)
  have he : ordered f (current v x hn) = f (current v x hn) := by
    funext c
    exact ite_eq_right hz
  simp only [replay,he]

theorem ordered_bound [Fintype X] (p : Lottery (Family v)) (C : ℝ)
    (h : SimulationBound (p.map replay) C) :
    SimulationBound (p.map (replay ∘ ordered)) C := by
  intro n x hn
  apply le_trans _ (h x hn)
  apply le_of_eq
  exact sum_congr rfl fun i _ ↦ congrArg (p.prob i * ·) (ordered_cost (p.draw i) x hn)

end OnlineMetricMatching.RunningTime.Doubling
