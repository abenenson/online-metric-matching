module

public import OnlineMetricMatching.PathAllocation.Laws.PrefixData
public import OnlineMetricMatching.PathAllocation.Coverage.CoverageOffers

/-!
# From local events to coverage for the lift

A tag may be empty off the terminals. Containment in the actual terminal
cell is sufficient, since site slack is nonnegative.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

namespace PrefixData

variable {cap : X → ℕ} {cell : V → X → Prop} (D : PrefixData cap cell R)
  (T : LiftTree V (Fin n))

theorem roomFor_mono (v : V) {a b : X → Prop} (h : ∀ x, a x → b x) :
    D.roomFor a ≤ D.roomFor b := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (D.slack_nonneg v x)
  by_cases ha : a x
  · rw [mark_true ha, mark_true (h x ha)]
  rw [mark_false ha]
  exact mark_nn _

variable {C O I : Type} [MetricSpace X] [Fintype O] [Fintype V]

/-- Actual event capacities from the common destination marginals. -/
def supply (F : Offers X R O V) (o : O) :=
  2 * F.weight o * ∑ z, D.μ (F.row o) z * mark (F.event o z)

omit [MetricSpace X] [Fintype O] [Fintype V] in
theorem supply_le (F : Offers X R O V) (v : V) (o : O) :
    D.supply F o ≤ 2 * F.weight o := by
  apply mul_le_of_le_one_right (mul_nonneg (by norm_num) (F.nonneg o))
  apply le_trans _ (D.rowLaw v (F.row o)).total.le
  apply sum_le_sum
  intro x _
  change D.μ (F.row o) x * _ ≤ D.μ (F.row o) x
  exact mul_le_of_le_one_right ((D.rowLaw v (F.row o)).nn x) (by unfold mark; split <;> simp)

/-- The menu and mesh imply a feasible comparison of mass at least the padded
variation. Route eligibility and capacity may also include extra options. -/
theorem liftCoverage (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (A : LiftState V O I) (data : V → CellData X C)
    (tag : V → X → V → Prop) (x : R → X) (F : V → Offers X R O V) (diam : ℝ)
    (matchCell : ∀ v ∈ T.edges, (data v).v = cell v)
    (inside : ∀ v ∈ T.edges, ∀ z t, tag v z t → cell t z)
    (menu : ∀ v ∈ T.edges, (data v).Menu (tag v) x (F v))
    (mesh : ∀ v ∈ T.edges, (data v).Mesh R diam)
    (eligible : ∀ v ∈ T.edges, ∀ o t, (F v).ok o t → (A.routes v).edge o t)
    (caps : ∀ v ∈ T.edges, ∀ o, D.supply (F v) o ≤ (A.routes v).cap o) :
    LiftCoverage (D.tree T) A := by
  intro v hv
  let L := D.law v
  obtain ⟨y,hy,hV⟩ := (data v).coverage (tag v) x (F v) (menu v hv) (mesh v hv)
    (fun z ↦ cap z) L.P L.A L.feasible
  refine ⟨y, ⟨hy.nonneg, fun o t ht ↦ hy.support o t (mt (eligible v hv o t) ht), ?_, ?_⟩, ?_⟩
  · intro o
    apply (hy.row o).trans
    rw [L.event]
    unfold L
    rw [D.common]
    exact caps v hv o
  · intro t
    apply (hy.col t).trans
    rw [D.mean T hn root]
    apply le_trans _ (D.roomFor_mono v (a := fun z ↦ tag v z t) (fun z ↦ inside v hv z t))
    exact (D.roomFor_avg v _).symm.le
  · rw [matchCell v hv] at hV
    rw [D.variation T hn]
    exact hV

end PrefixData
end OnlineMetricMatching.PathAllocation
