module

public import OnlineMetricMatching.PathAllocation.Coverage.CoverageOffers
import Mathlib.Tactic.Ring

/-! # Coverage in terms of marginal tables

A cell can use its own realization of the past rows. The resulting matrix
only has to respect the common row marginals and this cell's count law.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {I J X R O W C : Type} [Fintype I] [Fintype J]

namespace Law

theorem push_avg (P : Law I) (g : I → J) (m : J → ℝ)
    (marg : ∀ j, (P.avg fun i => mark (g i = j)) = m j) (f : J → ℝ) :
    (P.avg fun i => f (g i)) = ∑ j, m j * f j := by
  simp_rw [← marg]
  unfold avg
  simp only [sum_mul, mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => P.p i * (mark (g i = j) * f j))]
  simp only [← mul_sum, mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem push_variation (P : Law I) (M : Law J) (g : I → J) (N : J → ℝ) (n : I → ℝ)
    (count : ∀ i, n i = N (g i)) (marg : ∀ j, (P.avg fun i => mark (g i = j)) = M.p j) :
    P.variation n = M.variation N := by
  have h (f : J → ℝ) : (P.avg fun i => f (g i)) = M.avg f := P.push_avg g M.p marg f
  unfold variation
  simp_rw [count]
  have hi (i) := h (fun j => |N j - N (g i)|)
  simp_rw [hi]
  rw [h (fun j => M.avg fun k => |N k - N j|)]

theorem avg_sub (P : Law I) (a : ℝ) (f : I → ℝ) :
    (P.avg fun i => a - f i) = a - P.avg f := by
  simp [avg, mul_sub, sum_sub_distrib, ← sum_mul, P.total]

end Law

variable [Fintype X] [Fintype R] [Fintype O] [Fintype W]

/-- Offer capacity from a row table and an event on that row alone. -/
def Offers.capacity (F : Offers X R O W) (μ : R → X → ℝ) (o : O) :=
  2 * F.weight o * ∑ z, μ (F.row o) z * mark (F.event o z)

def terminalCapacity (tag : X → W → Prop) (cap : X → ℝ) (μ : R → X → ℝ) (w : W) :=
  ∑ z, (cap z - ∑ i, μ i z) * mark (tag z w)

omit [Fintype O] [Fintype W] in
theorem mean_room (tag : X → W → Prop) (cap : X → ℝ) (P : Law I) (Y : I → R → X)
    (μ : R → X → ℝ) (marg : ∀ i z, (P.avg fun t => mark (Y t i = z)) = μ i z) (w : W) :
    (P.avg fun t => room tag cap (Y t) w) = terminalCapacity tag cap μ w := by
  unfold room terminalCapacity
  rw [P.commute]
  apply sum_congr rfl
  intro z _
  simp only [mul_comm _ (mark (tag z w)), Law.scale, Law.avg_sub, occ, Law.commute, marg]

/-- The count at v is read via g from each feasible assignment. No coupling
of these assignments with those used for other cells is required. -/
theorem CellData.coverage_law [MetricSpace X] (D : CellData X C)
    (tag : X → W → Prop) (x : R → X) (F : Offers X R O W)
    (menu : D.Menu tag x F) {diam : ℝ} (mesh : D.Mesh R diam)
    (cap : X → ℝ) (P : Law I) (Y : I → R → X) (feas : ∀ t z, occ (Y t) z ≤ cap z)
    (μ : R → X → ℝ) (marg : ∀ i z, (P.avg fun t => mark (Y t i = z)) = μ i z)
    (M : Law J) (N : J → ℝ) (g : I → J) (count : ∀ t, remaining D.v cap (Y t) = N (g t))
    (law : ∀ j, (P.avg fun t => mark (g t = j)) = M.p j) :
    ∃ y, CoverageFeasible F.ok (F.capacity μ) (terminalCapacity tag cap μ) y ∧
      M.variation N ≤ ∑ o, ∑ w, y o w := by
  have hs (o) := P.push_avg (fun t => Y t (F.row o)) _ (marg (F.row o))
    (fun z => mark (F.event o z))
  have h := D.coverage tag x F menu mesh cap P Y feas
  simp_rw [hs, mean_room tag cap P Y μ marg, P.push_variation M g N _ count law] at h
  exact h

end OnlineMetricMatching.PathAllocation
