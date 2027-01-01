module

public import OnlineMetricMatching.PathAllocation.Coverage.SampleMenu
public import OnlineMetricMatching.PathAllocation.Lift.SeparateLawsLift

/-! The sampled geometry, separate count laws, and common-row offer table. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleLift
open Finset
open scoped Classical
open SampleTree (H)
open SampleMenu (O)

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} {n : ℕ} (D : SiteMetric X) (ω : Tape X (n+1))
  (m k J : ℕ) (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X)

/-- Only the geometry and the count index type are read from this tree. -/
def base := (H D ω).tree 0 (0 : (H D ω).Vertex → Fin m → ℝ)

def tree := laws.tree (base D ω m)

def state := (H D ω).state J (SampleMenu.treeOffers D ω k J xs laws.μ) S

omit [MetricSpace X] in
theorem partitions : SeparateLaws.Partitions (H D ω).cell (base D ω m) := by
  intro w hw x
  unfold base at hw ⊢
  rw [RouteTree.filter_children] at hw ⊢
  rcases Nat.eq_zero_or_pos ((H D ω).ht w) with h | h
  · rw [(H D ω).no_children h] at hw
    exact (not_nonempty_empty hw).elim
  exact (H D ω).child_sum h x 1

theorem data : LiftData (tree D ω m laws) (state D ω k J xs laws S) J := by
  let G := H D ω
  have h := laws.valid (base D ω m) G.dist_self G.dist_tri G.dist_symm
    (fun v _ ↦ G.len_pos v) (fun _ hv ↦ (G.dist_parent (G.mem_edges.mp hv)).le)
  exact G.liftData (mass := (tree D ω m laws).mass) (tail := (tree D ω m laws).tail)
    S h.mass (fun v hv ↦ h.prob v (G.mem_edges.mpr hv)) (SampleMenu.facts D ω k J xs laws.μ)

omit [Nonempty X] [MetricSpace X] in
/-- A pair of vertices uses at most two edges at each scale, including
when either path starts above the leaves. -/
theorem dist_bound (u v : (H D ω).Vertex) :
    (H D ω).dist u v ≤ 2 * (4 / 3 * 4^n) := by
  have h : ∑ i : Fin (n+1), (4 : ℝ)^i.val ≤ 4/3 * 4^n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (4 : ℝ)^j)]
    exact geometric_length n
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold RouteTree.apart
  split_ifs <;> norm_num

omit [Nonempty X] [MetricSpace X] in
theorem diameter {k : ℕ} (hk : 0 < k) (w : Tape X (topLevel k+1))
    (u v : (H D w).Vertex) : (H D w).dist u v ≤ 64/3 * (k : ℝ)^2 := by
  have h : (4 : ℝ)^topLevel k ≤ 8 * (k : ℝ)^2 := by
    exact_mod_cast (topLevel_bounds hk).2
  exact (dist_bound D w u v).trans (by linarith only [h])

theorem restriction {S S' : Finset X} (hs : S' ⊆ S) :
    LiftRestriction (tree D ω m laws) (state D ω k J xs laws S)
      (state D ω k J xs laws S') (H D ω).Above :=
  (H D ω).restriction (tree D ω m laws).mass (tree D ω m laws).tail J
    (SampleMenu.treeOffers D ω k J xs laws.μ) hs

omit [Nonempty X] in
theorem count_mono {S S' : Finset X} (hs : S' ⊆ S) :
    (state D ω k J xs laws S).count ≤ (state D ω k J xs laws S').count :=
  fun v ↦ card_le_card ((H D ω).lost_mono hs v)

omit [Nonempty X] in
/-- Surviving offers have exactly their old caps, eligibility and weights.
Discounts, paths and endpoint choices depend only on geometry and support. -/
theorem delete_state (r : R) (v : (H D ω).Vertex) (o : O {j // j ≠ r} n k) :
    let a := state D ω k J (fun j : {j // j ≠ r} ↦ xs j.val) (laws.delete r) S
    let b := state D ω k J xs laws S
    let i : O R n k := (o.1.val, o.2)
    a.S = b.S ∧ a.dead = b.dead ∧ a.count = b.count ∧
    (a.routes v).path = (b.routes v).path ∧ (a.routes v).allowed = (b.routes v).allowed ∧
    (a.routes v).edge o = (b.routes v).edge i ∧
    (a.routes v).cap o = (b.routes v).cap i ∧
    (a.routes v).weight o = (b.routes v).weight i := by
  dsimp only [state, RouteTree.state, RouteTree.routes, SampleMenu.treeOffers,
    SampleMenu.treeOffersBy]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end OnlineMetricMatching.PathAllocation.SampleLift
