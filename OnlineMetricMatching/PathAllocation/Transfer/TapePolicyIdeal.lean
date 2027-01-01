module

public import OnlineMetricMatching.PathAllocation.Hierarchy.HierarchyGeometry
public import OnlineMetricMatching.PathAllocation.Transfer.TwoPass

/-!
# Ideal component lottery

The cost proof uses a uniform finite seed. The separate tape implementation
compares its draws with this lottery on the same rounded metric.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TapePolicy

open TwoPass
open scoped Classical

variable {X S : Type} [Fintype S] {k : ℕ}

/-- One numbered hierarchy and ensemble input per run. -/
abbrev Seed (X : Type) (k : ℕ) := FiniteCoins.Input X k (topLevel k + 1)

variable [Fintype X] (hk : 1 ≤ k)

/-- The uniform ideal law, before implementation by finite words. -/
def ideal (hk : 1 ≤ k) (σ : Seed X k → Rule (X × ℝ) S) : Algorithm (X × ℝ) S :=
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  uniformTape σ

variable [MetricSpace X]

omit [Fintype X] in
/-- The rounded metric still has the same diameter and separation bounds,
and every off-diagonal distance is an integer. -/
theorem rounded_geometry (g : Geometry X k) :
    @Geometry X (rounded X hk) k ∧ ∀ x y : X, ∃ m : ℕ,
      @dist X (rounded X hk).toDist x y = (m : ℝ) := by
  refine ⟨?_, fun x y ↦ ⟨⌈min (dist x y) ((k : ℝ)^2)⌉₊, rfl⟩⟩
  intro x y hn
  obtain ⟨hl, hu⟩ := g x y hn
  change 1 ≤ (⌈min (dist x y) ((k : ℝ)^2)⌉₊ : ℝ) ∧ _
  change _ ∧ (⌈min (dist x y) ((k : ℝ)^2)⌉₊ : ℝ) ≤ (k : ℝ)^2
  rw [min_eq_left hu]
  refine ⟨hl.trans (Nat.le_ceil _), ?_⟩
  have h : ⌈dist x y⌉₊ ≤ k ^ 2 := Nat.ceil_le.mpr (by simpa using hu)
  exact_mod_cast h

/-- The only algorithmic estimates required are for the integer distances.
The ideal lottery samples a single hierarchy and ensemble index uniformly. -/
def Estimates (hk : 1 ≤ k) (e : ℕ) (C : ℝ) (v : S → X)
    (σ : Seed X k → Rule (X × ℝ) S) (M : Marker X S) : Prop :=
  @Primitive X S _ (rounded X hk) k e C v (ideal hk σ) ∧
  @MarkBounds X S _ (rounded X hk) k C v M

end OnlineMetricMatching.PathAllocation.TapePolicy
