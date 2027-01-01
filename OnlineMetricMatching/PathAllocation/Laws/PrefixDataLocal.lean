module

public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataCoverage
public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataCoupling

/-!
# Padded formulas for a single cell

Nothing in this module equates different local marginals. Every supply
and every room on the right uses the current law's own row probabilities.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

namespace LocalLaw

variable {cap : X → ℕ} (L : LocalLaw cap R) (s : X → Prop)

/-- Zero padding of one cell to an arbitrary common width. -/
def paddedTail (n : ℕ) (k : Fin n) := (L.countLaw s).tail k.val

theorem padded_mean (hn : cellCap cap s ≤ n) :
    ∑ k, L.paddedTail s n k =
      (cellCap cap s : ℝ) - ∑ r, ∑ x, L.marginal r x * mark (s x) := by
  rw [← L.mean_room, L.mean_tail]
  exact (L.countLaw s).sum_padded hn id rfl

theorem padded_variation (hn : cellCap cap s ≤ n) :
    ∑ k, L.paddedTail s n k * (1 - L.paddedTail s n k) =
      L.P.variation (fun i ↦ remaining s (fun x ↦ cap x) (L.A i)) := by
  rw [L.variation_tail]
  exact (L.countLaw s).sum_padded hn (fun p ↦ p * (1-p)) (by simp)

/-- The actual probability of a decrement uses just the deleted row. -/
theorem padded_delete (hn : cellCap cap s ≤ n) (r : R) :
    ∃ c : RowCharge.Coupling (CountSample n) n (∑ x, L.marginal r x * mark (s x)),
      (∀ k : Fin n, c.tail c.pre k.val = (L.delete r).paddedTail s n k) ∧
      (∀ k : Fin n, c.tail c.post k.val = L.paddedTail s n k) := by
  obtain ⟨C,h₀,h₁,hd,_,hs⟩ := L.delete_coupling s r
  have he : C.avg (fun a ↦ mark (s a.2.2)) = ∑ x, L.marginal r x * mark (s x) := by
    rw [← C.avg_image (fun a ↦ a.2.2) (fun x ↦ mark (s x))]
    simp only [Law.avg, hd]
  obtain ⟨c,pre,post⟩ := C.project_step hn s hs he
  rw [h₀] at pre
  rw [h₁] at post
  exact ⟨c, fun k ↦ pre k.val, fun k ↦ post k.val⟩

/-- Coverage with the local site's probabilities, including terminal rooms.
Transfer to other marginals is a separate step. -/
theorem padded_coverage {C O W : Type} [MetricSpace X] [Fintype O] [Fintype W]
    (data : CellData X C) (hn : cellCap cap data.v ≤ n)
    (tag : X → W → Prop) (x : R → X) (F : Offers X R O W) {diam : ℝ}
    (menu : data.Menu tag x F) (mesh : data.Mesh R diam) :
    ∃ y, Feasible F.ok
      (fun o ↦ 2 * F.weight o * ∑ z, L.marginal (F.row o) z * mark (F.event o z))
      (fun w ↦ (cellCap cap (fun z ↦ tag z w) : ℝ) -
        ∑ r, ∑ z, L.marginal r z * mark (tag z w)) y ∧
      ∑ k, L.paddedTail data.v n k * (1 - L.paddedTail data.v n k) ≤ allocated y := by
  obtain ⟨y,hy,hV⟩ := L.coverage F data.v tag x (fun i j ↦
    data.pays tag x F (L.A i) (L.A j) menu mesh)
  rw [L.padded_variation data.v hn, L.variation_tail]
  exact ⟨y, ⟨hy.nonneg, hy.support, hy.row, hy.col⟩, hV⟩

end LocalLaw
end OnlineMetricMatching.PathAllocation
