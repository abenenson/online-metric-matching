module

public import OnlineMetricMatching.PathAllocation.Service.EnvelopeData
public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataEndpoints

/-!
# Endpoints of the sampled envelope

`Envelope.initial` cancels the full inventory against prices along the occupied paths.
`Envelope.final_le` tests the envelope on a deterministic assignment with no disagreement.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Finset
open scoped Classical

namespace RouteTree

variable {X C : Type} {N : ℕ} [Fintype X] (G : RouteTree X C N)

/-- Every vertex has a site below it, so full support loses no ancestor. -/
theorem lost_univ (v : G.Vertex) : G.lost univ v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (mem_filter.mp (mem_filter.mp hw).1).2.2
  exact h ⟨G.leaf (G.site w), mem_image_of_mem _ (mem_univ _),
    (G.above_leaf w _).mpr (G.node_site w)⟩

variable [Nonempty X]

/-- The edges visited by a site occur once each in order of height. -/
theorem cell_telescope {K : Type} (a : ℝ) (t : G.Vertex → K → ℝ)
    (f : G.Vertex → ℝ) (x : X) :
    f G.root + ∑ v ∈ (G.tree a t).edges, (f v - f (G.parent v)) * mark (G.cell v x) =
      f (G.leaf x) := by
  have path : (∑ v ∈ (G.tree a t).edges, (f v - f (G.parent v)) * mark (G.cell v x)) =
      ∑ i ∈ range N, (f (G.node i x) - f (G.node (i+1) x)) := by
    simp only [mark, mul_ite, mul_one, mul_zero, ← sum_filter]
    apply sum_bij (fun v _ ↦ G.ht v)
    · intro v hv
      exact mem_range.mpr (G.mem_edges.mp (mem_filter.mp hv).1)
    · intro v hv w hw he
      exact G.above_unique (mem_filter.mp hv).2 (mem_filter.mp hw).2 he
    · intro i hi
      have lt := mem_range.mp hi
      have ht := G.ht_node i x lt.le
      refine ⟨G.node i x, mem_filter.mpr
        ⟨G.mem_edges.mpr (ht.trans_lt lt), (G.above_leaf _ x).mpr ?_⟩, ht⟩
      rw [ht]
    · intro v hv
      have eq := (G.above_leaf v x).mp (mem_filter.mp hv).2
      rw [← G.parent_node x (G.present v).1, eq]
  rw [path, sum_range_sub' (fun i ↦ f (G.node i x)), G.node_top]
  simp [leaf]

end RouteTree

variable {X R V : Type} [Fintype X] [Fintype R] {cap : X → ℕ} {m n : ℕ}

namespace SeparateLaws

variable (cell : V → X → Prop)

/-- Give every vertex the same one-point law, with its own marginals as the row table. -/
def deterministic (A : R → X) (feas : ∀ x, occ A x ≤ (cap x : ℝ)) : SeparateLaws cap cell R := by
  let L : LocalLaw cap R :=
    { I := Unit
      P := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp⟩
      A := fun _ ↦ A
      feasible := fun _ ↦ feas }
  exact ⟨fun _ ↦ L, SampleMenu.localRows L⟩

variable (A : R → X) (feas : ∀ x, occ A x ≤ (cap x : ℝ))

/-- The row table evaluates a charge at the specified destination. -/
theorem deterministic_avg (r : R) (g : X → ℝ) :
    ((deterministic cell A feas).μ r).avg g = g (A r) := by
  simp [deterministic, SampleMenu.localRows, RowCharge.Law.avg, LocalLaw.marginal,
    Law.avg, mark, ite_mul]

/-- The disagreement penalty vanishes identically for the deterministic comparison. -/
theorem deterministic_error [Fintype V] (T : LiftTree V (Fin m)) :
    (deterministic cell A feas).E T = 0 := by
  simp [E, errorAt, rowError, deterministic, SampleMenu.localRows]

variable {cell}

/-- At completion each vertex separately has zero tails, even with truncated padding. -/
theorem full_tail (L : SeparateLaws cap cell R) (full : Fintype.card R = ∑ x, cap x)
    (T : LiftTree V (Fin m)) (v : V) (i : Fin m) : (L.tree T).tail v i = 0 := by
  let T' : LiftTree V (Fin (m + ∑ x, cap x)) :=
    ⟨T.root, T.parent, T.len, T.dist, 0, T.mass⟩
  exact (L.single v).final_tail T' (Nat.le_add_left _ _) full v
    ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩

end SeparateLaws

namespace Envelope

open SampleTree (H depth)
open SampleLift (tree state base)
open SampleParameters (beta delta rho)

variable [Nonempty X] [MetricSpace X] (D : SiteMetric X) (ω : Tape X (n+1))
  (k : ℕ) (xs : R → X) (charge : R → X → ℝ) (B₁ : ℝ)

/-- With no rows and every site live the full inventory cancels the entire value.
Zero capacities are allowed as well. -/
theorem initial [IsEmpty R] (hm : ∑ x, cap x ≤ m) :
    Upper D ω m k cap xs charge B₁ univ (fun x ↦ (cap x : ℝ)) 0 := by
  intro L f y _ hy
  let P : PrefixData cap (H D ω).cell R :=
    ⟨L.law, fun r ↦ (L.μ r).mass, fun _ ↦ funext fun r ↦ isEmptyElim r⟩
  have value : liftValue (tree D ω m L) (state D ω k (depth k) xs L univ)
      (beta k) (delta k) (rho k) f y = ∑ x, (cap x : ℝ) * f ((H D ω).leaf x) :=
    P.initial_value (base D ω m) (A := state D ω k (depth k) xs L univ) (z := y) hm
      (fun v _ ↦ (H D ω).len_pos v)
      (fun v _ _ ↦ congrArg card ((H D ω).lost_univ v))
      (fun _ _ o ↦ isEmptyElim o.1) hy _ _ _ f _
      ((H D ω).cell_telescope 0 (0 : (H D ω).Vertex → Fin m → ℝ) f)
  simp [value]

variable {D ω k xs charge B₁}

/-- A full feasible comparison gives a lower bound even if no site remains live. -/
theorem final_le {S : Finset X} {p : ℝ} (h : Upper D ω m k cap xs charge B₁ S 0 p)
    (full : Fintype.card R = ∑ x, cap x) (A : R → X) (feas : ∀ x, occ A x ≤ (cap x : ℝ)) :
    -(∑ r, charge r (A r)) ≤ p := by
  let L := SeparateLaws.deterministic (H D ω).cell A feas
  have lip : PriceLip (H D ω).dist 0 := fun v w ↦ by
    simpa using (H D ω).dist_nonneg v w
  have test := h L 0 0 lip (SampleLift.zero_plans D ω m k (depth k) xs L S)
  have value : liftValue (tree D ω m L) (state D ω k (depth k) xs L S)
      (beta k) (delta k) (rho k) 0 0 = 0 := by
    have mass : (L.tree (base D ω m)).mass = 0 := by simp [SeparateLaws.tree, full]
    simp [liftValue, tree, LiftTree.term, LiftTree.mean, L.full_tail full, tailValue,
      LiftRoutes.reward, routeReward, routeFlow, offerReward, flowEntropy, mass]
  rw [value] at test
  simpa [L, SeparateLaws.deterministic_avg, SeparateLaws.deterministic_error] using test

end Envelope
end OnlineMetricMatching.PathAllocation
