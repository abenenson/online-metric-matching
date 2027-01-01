module

public import OnlineMetricMatching.PathAllocation.Lift.Allocation
public import OnlineMetricMatching.PathAllocation.Routes.Code
public import OnlineMetricMatching.PathAllocation.Coverage.CoverageLaw

/-!
# Paid routes with exact marginals

`CellData.routed_half` gives attainment and the half bound for every optimizer
from one realization of a cell's marginals. `Offers.routed_half` works directly
with the assignment law when payments along trails are given.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Set

section Allocation

variable {O W D E : Type} [Fintype O] [Fintype W]

/-- The packing uses exactly the row and column constraints of the optimizer. -/
theorem CoverageFeasible.feasible {ok : O → W → Prop} {s : O → ℝ} {q : W → ℝ}
    {y : O → W → ℝ} (h : CoverageFeasible ok s q y) : Feasible ok s q y := by
  exact ⟨h.nonneg, h.support, h.row, h.col⟩

/-- Each eligible pair admits an extension in `D`. Every allowed extension
traverses a paid edge in `E` of its own offer. -/
structure PaidRoutes (ok : O → W → Prop) (D E : Type) where
  allowed : O → W → D → Prop
  owner : E → O
  path : E → Finset (W × D)
  weight : E → ℝ
  price : E → ℝ
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1
  weight_pos : ∀ e, 0 < weight e
  bounded : ∀ e, price e ∈ priceRange
  extend : ∀ o t, ok o t → ∃ d, allowed o t d
  paid : ∀ o t d, allowed o t d → ∃ e, owner e = o ∧ (t, d) ∈ path e

variable [Fintype D] [Fintype E] {ok : O → W → Prop}

/-- A feasible routed maximizer at fixed prices, with offer weights `ω`,
offer capacities `s` and terminal capacities `q`. -/
def PaidRoutes.Optimum (r : PaidRoutes ok D E) (ω s : O → ℝ) (q : W → ℝ)
    (z : O → W → D → ℝ) : Prop :=
  Routed ok s q r.allowed z ∧
    IsMaxOn (routeReward r.δ ω r.owner r.path r.weight r.price)
      {u | Routed ok s q r.allowed u} z

private theorem PaidRoutes.half (r : PaidRoutes ok D E) {ω s : O → ℝ} {q : W → ℝ}
    {V : ℝ} (hs : ∀ o, s o ≤ 2 * ω o)
    (cover : ∃ y, CoverageFeasible ok s q y ∧ V ≤ allocated y) :
    (∃ z, r.Optimum ω s q z) ∧ ∀ z, r.Optimum ω s q z → V / 2 ≤ allocated (collapse z) := by
  obtain ⟨y, hy, hv⟩ := cover
  refine ⟨exists_routeReward_max hy.feasible r.allowed r.δ ω r.owner r.path r.weight r.price, ?_⟩
  intro z hz
  exact half_of_routeReward_max r.positive r.small hs r.weight_pos r.bounded r.extend r.paid
    hz.1 hz.2 ⟨y, hy.feasible, hv⟩

variable {I J X R C : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype R]

private theorem event_cap (P : Law I) (a : I → Prop) {u : ℝ} (hu : 0 ≤ u) :
    2 * u * P.avg (fun i ↦ mark (a i)) ≤ 2 * u := by
  apply mul_le_of_le_one_right (mul_nonneg zero_le_two hu)
  refine (P.mono (g := fun _ ↦ 1) ?_).trans_eq (P.const 1)
  intro i
  unfold mark
  split <;> simp

/-- At the level of samples, paid trails supply a comparison allocation.
The same assignment law determines the caps and the count variation. -/
theorem Offers.routed_half (F : Offers X R O W) (v : X → Prop) (tag : X → W → Prop)
    (x : R → X) (cap : X → ℝ) (P : Law I) (Y : I → R → X)
    (feas : ∀ i z, occ (Y i) z ≤ cap z)
    (pay : ∀ i j, F.Pays v tag x (Y i) (Y j)) (r : PaidRoutes F.ok D E) :
    let s := fun o ↦ 2 * F.weight o * P.avg (fun i ↦ mark (F.event o (Y i (F.row o))))
    let q := fun w ↦ P.avg fun i ↦ room tag cap (Y i) w
    (∃ z, r.Optimum F.weight s q z) ∧ ∀ z, r.Optimum F.weight s q z →
      P.variation (fun i ↦ remaining v cap (Y i)) / 2 ≤ allocated (collapse z) := by
  exact r.half (fun o ↦ event_cap P _ (F.nonneg o)) (F.coverage v tag x cap P Y feas pay)

/-- The optimizer sees only the common row marginals and the count law.
One feasible realization at this cell suffices, with no joint law across cells. -/
theorem CellData.routed_half [MetricSpace X] (cell : CellData X C)
    (tag : X → W → Prop) (x : R → X) (F : Offers X R O W)
    (menu : cell.Menu tag x F) {diam : ℝ} (mesh : cell.Mesh R diam)
    (cap : X → ℝ) (P : Law I) (Y : I → R → X) (feas : ∀ t z, occ (Y t) z ≤ cap z)
    (μ : R → X → ℝ) (marg : ∀ i z, (P.avg fun t ↦ mark (Y t i = z)) = μ i z)
    (M : Law J) (N : J → ℝ) (g : I → J) (count : ∀ t, remaining cell.v cap (Y t) = N (g t))
    (law : ∀ j, (P.avg fun t ↦ mark (g t = j)) = M.p j) (r : PaidRoutes F.ok D E) :
    let q := terminalCapacity tag cap μ
    (∃ z, r.Optimum F.weight (F.capacity μ) q z) ∧
      ∀ z, r.Optimum F.weight (F.capacity μ) q z → M.variation N / 2 ≤ allocated (collapse z) := by
  refine r.half ?_ (cell.coverage_law tag x F menu mesh cap P Y feas μ marg M N g count law)
  intro o
  unfold Offers.capacity
  rw [← P.push_avg (fun t ↦ Y t (F.row o)) _ (marg (F.row o)) (fun z ↦ mark (F.event o z))]
  exact event_cap P _ (F.nonneg o)

end Allocation

end OnlineMetricMatching.PathAllocation
