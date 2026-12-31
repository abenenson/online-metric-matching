module

public import OnlineMetricMatching.GuideCosts.PriceVariation

/-!
# The fixed auxiliary metric

Taking the supremum over the full coin cube, including the faces,
makes every realized guide price 1-Lipschitz for one metric. The
deterministic variation estimate bounds the added distance.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset MeasureTheory Function Filter
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j i r c : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}


instance : Nonempty Coins := ⟨⟨0,0,0⟩⟩

namespace Auxiliary
def diameter (p : Coins → X → ℝ) (x y : X) :=
  sSup (Set.range fun c ↦ |p c x - p c y|)

omit [MetricSpace X] [Fintype X] in
theorem le_diameter {p : Coins → X → ℝ} {b : X → X → ℝ}
    (hp : ∀ x y c, |p c x - p c y| ≤ b x y) (x y : X) (c : Coins) :
    |p c x - p c y| ≤ diameter p x y :=
  le_csSup ⟨b x y, by rintro _ ⟨u,rfl⟩; exact hp x y u⟩ (Set.mem_range_self c)

@[instance_reducible] def priceMetric (p : Coins → X → ℝ) {b : X → X → ℝ}
    (hp : ∀ x y c, |p c x - p c y| ≤ b x y) : MetricSpace X where
  dist x y := dist x y + diameter p x y
  dist_self x := by simp [diameter]
  dist_comm x y := by
    unfold diameter
    rw [dist_comm]
    simp_rw [abs_sub_comm (p _ x)]
  dist_triangle x y u := by
    rw [add_add_add_comm]
    refine add_le_add (dist_triangle _ _ _) (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨c,rfl⟩
    exact (abs_sub_le _ (p c y) _).trans
      (add_le_add (le_diameter hp x y c) (le_diameter hp y u c))
  eq_of_dist_eq_zero := by
    intro x y he
    have ht : 0 ≤ diameter p x y :=
      (abs_nonneg _).trans (le_diameter hp x y (Classical.arbitrary _))
    exact dist_eq_zero.mp (le_antisymm ((le_add_of_nonneg_right ht).trans_eq he) dist_nonneg)


@[instance_reducible] def metric (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) :
    MetricSpace X := priceMetric _ (price_variation hk hn r)

theorem lipschitz (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) (c : Coins) :
    let θ := price k u σ N r c
    letI := metric hk hn r
    LipschitzWith 1 θ := by
  refine @LipschitzWith.mk_one X ℝ (metric hk hn r).toPseudoMetricSpace _ (price k u σ N r c) ?_
  intro x y
  rw [Real.dist_eq]
  exact (le_diameter (price_variation hk hn r) x y c).trans (le_add_of_nonneg_left dist_nonneg)

theorem distance_le (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) (x y : X) :
    guideDist k u σ N r x y ≤ dist x y + priceBound k u σ r x y := by
  refine add_le_add le_rfl (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨o,rfl⟩
  exact price_variation hk hn r x y o

end Auxiliary

end OnlineMetricMatching.SegmentGuides
