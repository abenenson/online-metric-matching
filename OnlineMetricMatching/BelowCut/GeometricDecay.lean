module

public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Geometric tails of the tree weight

The tree discounts descendant counts by depth. The identity for the tail of the
discounted weights lets the path estimate bound all depths after the cutoff at once.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Scales
open Finset Real
open scoped Classical

def decay (d : ℕ) := ((2 : ℝ) ^ d)⁻¹ * ((d : ℝ) + 1) ^ 2

def tailPoly (d : ℕ) := (d : ℝ) ^ 2 + 6 * d + 11

lemma decay_tail (a b : ℕ) : (∑ d ∈ Ioc a b, decay d) ≤ tailPoly a / 2 ^ a := by
  by_cases h : a ≤ b
  · have he : (∑ d ∈ Ioc a b, decay d) =
        tailPoly a / 2 ^ a - tailPoly b / 2 ^ b := by
      induction b, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb, ih]
        unfold decay tailPoly
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    rw [he]
    exact sub_le_self _ (by unfold tailPoly; positivity)
  rw [Ioc_eq_empty_of_le (by omega), sum_empty]
  unfold tailPoly
  positivity

end OnlineMetricMatching.Scales
