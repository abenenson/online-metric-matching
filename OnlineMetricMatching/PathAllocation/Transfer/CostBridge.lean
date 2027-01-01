module

public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarker
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParameters
public import OnlineMetricMatching.PathAllocation.Transfer.TapePolicyIdeal

/-!
# From marked service on integer sites to the competitive ratio

`Supply` asks for the ideal marked service on a nonempty component. The global
size parameter and a single constant govern all component sizes. The online
marker and both independent draws are supplied by the cost reduction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.CostBridge

open Filter TwoPass

/-- The marked service may use the given label order, site order and distance
table. A fixed additional cutoff can be absorbed into the initial range. -/
def Supply (C : ℝ) (N : ℕ := 0) : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k), N ≤ k → SampleParameters.Bounds k →
    ∀ (X : Type) [MetricSpace X] [Fintype X] [Nonempty X] (S : Type) [Fintype S]
      (v : S → X), Function.Surjective v → 1 ≤ Fintype.card S → Fintype.card S ≤ k →
      ∀ (_f : S ≃ Fin (Fintype.card S)) (_sites : Fin (Fintype.card X) ≃ X)
        (D : SiteMetric X), (∀ x y, dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k ^ 2) →
        ∃ σ : TapePolicy.Seed X k → Rule (X × ℝ) S, Primitive k 12 C v (TapePolicy.ideal hk σ)

variable {X S : Type} [MetricSpace X] {k N : ℕ} {C : ℝ}

/-- The natural ceiling preserves separation and the triangle inequality. -/
def ceilMetric (X : Type) [MetricSpace X] : SiteMetric X where
  dist x y := ⌈dist x y⌉₊
  refl x := by simp
  sep x y h := dist_eq_zero.mp (le_antisymm (Nat.ceil_eq_zero.mp h) dist_nonneg)
  symm x y := by rw [dist_comm]
  triangle x y z := (Nat.ceil_mono (dist_triangle x y z)).trans (Nat.ceil_add_le _ _)

theorem ceilMetric_le (g : Geometry X k) (x y : X) : (ceilMetric X).dist x y ≤ k ^ 2 :=
  Nat.ceil_le.mpr (by simpa using g.upper x y)

/-- Build the table required by `Supply` using only off-diagonal integrality. -/
theorem integer_siteMetric (g : Geometry X k)
    (hi : ∀ x y : X, x ≠ y → ∃ m : ℕ, dist x y = m) :
    ∃ D : SiteMetric X, (∀ x y, dist x y = (D.dist x y : ℝ)) ∧
      ∀ x y, D.dist x y ≤ k ^ 2 := by
  refine ⟨ceilMetric X, ?_, ceilMetric_le g⟩
  intro x y
  by_cases h : x = y
  · simp [h, SiteMetric.refl]
  obtain ⟨m, hm⟩ := hi x y h
  simp [ceilMetric, hm]

/-- On normalized sites the cap in `rounded` is inactive. The command can use
the ceiling of the original distance to populate the entire table. -/
theorem rounded_siteMetric (hk : 1 ≤ k) (g : Geometry X k) :
    ∃ D : SiteMetric X, (∀ x y, @dist X (rounded X hk).toDist x y = (D.dist x y : ℝ)) ∧
      (∀ x y, D.dist x y ≤ k ^ 2) ∧ ∀ x y, D.dist x y = ⌈dist x y⌉₊ := by
  refine ⟨ceilMetric X, ?_, ceilMetric_le g, fun _ _ ↦ rfl⟩
  intro x y
  change (⌈min (dist x y) ((k : ℝ) ^ 2)⌉₊ : ℝ) = _
  rw [min_eq_left (g.upper x y)]
  rfl

/-- Pair any given ideal service on the rounded space with the online marker
computed in that same metric, preserving its exponent and constant. -/
theorem rounded_estimates [Fintype X] [Nonempty X] [Fintype S] {e : ℕ}
    (hk : 1 ≤ k) (g : Geometry X k) (hC : 4 ≤ C) (v : S → X)
    (f : S ≃ Fin (Fintype.card S)) (hm : 1 ≤ Fintype.card S) (hmk : Fintype.card S ≤ k)
    (σ : TapePolicy.Seed X k → Rule (X × ℝ) S)
    (hp : @Primitive X S _ (rounded X hk) k e C v (TapePolicy.ideal hk σ)) :
    TapePolicy.Estimates hk e C v σ (@onlineMarker X S (rounded X hk) _ _ k v f) := by
  have gr := (TapePolicy.rounded_geometry hk g).1
  let := rounded X hk
  exact ⟨hp, onlineMarker_markBounds v f hm hmk gr hC⟩

/-- Supply the large nonempty cases of the two-pass reduction. -/
theorem inputs (hC : 4 ≤ C) (h : Supply C N) : Inputs 12 C := by
  obtain ⟨k₀, h₀⟩ := SampleParameters.eventually_bounds
  refine eventually_atTop.mpr ⟨max N k₀, ?_⟩
  intro k hk X S _ _ _ v hv hm hmk g hi
  obtain ⟨hN, hk₀⟩ := max_le_iff.mp hk
  let := Fintype.ofFinite X
  let : Nonempty X := (Fintype.card_pos_iff.mp hm).map v
  obtain ⟨D, hd, hb⟩ := integer_siteMetric g hi
  let f := Fintype.equivFin S
  obtain ⟨σ, hp⟩ := h k (hm.trans hmk) hN (h₀ k hk₀) X S v hv hm hmk f
    (Fintype.equivFin X).symm D hd hb
  exact ⟨_, _, hp, onlineMarker_markBounds v f hm hmk g hC⟩

/-- The initial range, empty components and the final metric reduction require
no further properties of the marked service. -/
theorem matchingBound (hC : 4 ≤ C) (h : Supply C N) : MatchingBound :=
  matchingBound_of_integer (TwoPass.normalized (by linarith : 0 ≤ C) (inputs hC h))

end OnlineMetricMatching.PathAllocation.CostBridge
