module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.VertexSlotsGeometry
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTreeCell

/-!
# Sampled tree addresses

Real rows use equality of refined names, and the final row always agrees.
`sample_size_le` bounds the whole padded layout, including the root.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.VertexSlots

open SampleTree (H)
open scoped Classical

variable {X : Type} [Fintype X] {n : ℕ} (D : SiteMetric X) (ω : Tape X (n + 1))
  (sites : Fin (Fintype.card X) ≃ X)

/-- The comparison shared by cell, parent and ancestry tests on a sampled tree. -/
theorem sample_same (i : ℕ) (x y : X) :
    Same (H D ω) i x y ↔
      if h : i < n + 1 then D.refined ω ⟨i, h⟩ x = D.refined ω ⟨i, h⟩ y else True :=
  Iff.rfl

theorem sample_root (x y : X) : Same (H D ω) (n + 1) x y := by
  simp [sample_same]

theorem sample_node_eq_iff (i : Fin (n + 1)) (x y : X) :
    (H D ω).node i.val x = (H D ω).node i.val y ↔ D.refined ω i x = D.refined ω i y :=
  (H D ω).node_eq i.isLt x y

/-- Below the root, each row is scanned by equality of refined names alone. -/
theorem sample_active_iff (i : Fin (n + 1)) (j : Fin (Fintype.card X)) :
    Active (H D ω) sites i.val j ↔
      ∀ t < j, D.refined ω i (sites t) ≠ D.refined ω i (sites j) := by
  simp only [Active, ne_eq, sample_node_eq_iff D ω i]

/-- Locate the first match for a site at a real scale. The root key is `key_root`. -/
theorem sample_key_node_iff (i : Fin (n + 1)) (x : X) (j : Fin (Fintype.card X)) :
    (slots (H D ω) sites).key ((H D ω).node i.val x) = i.val * Fintype.card X + j.val ↔
      D.refined ω i (sites j) = D.refined ω i x ∧
        ∀ t < j, D.refined ω i (sites t) ≠ D.refined ω i x := by
  rw [key_eq_iff, (H D ω).ht_node _ _ i.isLt.le, and_iff_right rfl,
    first_node_iff _ _ i.isLt.le]
  simp only [ne_eq, sample_node_eq_iff D ω i]

/-- A sampled distance requires one refined equality test per common scale. -/
theorem sample_dist_of_key {v w : (H D ω).Vertex} {i k : ℕ} {j l : Fin (Fintype.card X)}
    (hv : (slots (H D ω) sites).key v = i * Fintype.card X + j.val)
    (hw : (slots (H D ω) sites).key w = k * Fintype.card X + l.val) :
    (H D ω).dist v w = ∑ r : Fin (n + 1), (4 : ℝ) ^ r.val *
      edgeCount i k r.val (D.refined ω r (sites j) = D.refined ω r (sites l)) :=
  dist_of_key _ sites hv hw

/-- The allocation bound is uniform in the metric, the tape and the site order. -/
theorem sample_size_le {k : ℕ} (hk : 1 ≤ k) (hX : Fintype.card X ≤ k)
    (w : Tape X (topLevel k + 1)) : (slots (H D w) sites).size ≤ (k + 1) ^ 5 := by
  have ht : topLevel k ≤ 2 * k ^ 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 4)).le
  have rows : topLevel k + 1 + 1 ≤ (k + 1) ^ 4 := by
    nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4)]
  rw [size, pow_succ]
  exact Nat.mul_le_mul rows (hX.trans (Nat.le_succ _))

end OnlineMetricMatching.PathAllocation.VertexSlots
