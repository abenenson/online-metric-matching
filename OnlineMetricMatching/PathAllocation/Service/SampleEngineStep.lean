module

public import OnlineMetricMatching.PathAllocation.Service.SampleEngineBatched
public import OnlineMetricMatching.PathAllocation.Service.SampleTrajectory

/-! `Engine.oneStep` instantiates the service guarantee on chronological
prefixes. The transport comparison can use it with any placement of labels. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleService

open Finset Transport
open scoped Classical

variable {X L : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype L] {k t : ℕ}
  (D : SiteMetric X) (ω : Tape X (topLevel k + 1)) (v : L → X)

private theorem prefix_mass (hk : 1 ≤ k) (ht : t < Fintype.card L * k^8)
    (y : Fin (t / k^8 + 1) → X × ℝ) (q : X → ℕ)
    (total : (∑ x, q x) = (Fintype.card L * k^8 - t) * k^24) :
    (∑ x, (prefixData D ω v t y q).z x) =
      (↑(∑ x, (prefixData D ω v t y q).cap x) : ℝ) - Fintype.card (Fin (t+1)) + 1 := by
  have h : 0 < k^24 := Nat.pow_pos hk
  rw [prefix_capacity, Fintype.card_fin]
  change (∑ x, (q x : ℝ) / ↑(k^24 : ℕ)) = _
  rw [← sum_div, ← Nat.cast_sum, total, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by exact_mod_cast h.ne'), Nat.cast_sub ht.le,
    Nat.cast_add, Nat.cast_one, ← sub_sub, sub_add_cancel]

namespace Engine

variable [ScanOrder X] (E : Engine X k)

/-- The service call made on the actual prefix. No facts about future marks
or the subsequent trace are needed to identify it. -/
theorem batched_play (hk : 1 ≤ k) (ht : t < Fintype.card L * k^8)
    (y : Fin (t / k^8 + 1) → X × ℝ) (q : X → ℕ) (h : ∃ x, 0 < q x) :
    (E.batched D ω v hk).play t y q =
      E.run (prefixData D ω v t y q) (prefix_live D ω v y q h)
        (by rw [prefix_capacity]; exact ht) := by
  change E.play D ω v t y q = _
  rw [play, dite_eq_left h, dite_eq_left ht]

/-- Every admissible marked stream satisfies the trajectory's one-step test.
Equality decisions used to count the copies may be chosen by the caller. -/
theorem oneStep [d : DecidableEq X] (hk : 1 ≤ k)
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (bounds : SampleParameters.Bounds k) (hL : Fintype.card L ≤ k) (hX : Fintype.card X ≤ k)
    (u : ℕ → X × ℝ)
    (hu : ∀ i < Fintype.card L, 1 / (k : ℝ) ≤ (u i).2 ∧ (u i).2 ≤ (k : ℝ)^4) :
    SampleTrajectory.OneStep D ω v u
      (fun i ↦ ChargeGrid.charge D ω k (SampleTree.depth k) (u i).1 (u i).2)
      (((k : ℝ)+1)^(100*14)) (E.batched D ω v hk) := by
  have ed : d = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst d
  intro t ht q total _
  let y := fun i : Fin (t / k^8 + 1) ↦ u i.val
  have live : ∃ x, 0 < q x := by
    have pos : 0 < ∑ x, q x := total.symm ▸
      Nat.mul_pos (Nat.sub_pos_of_lt ht) (Nat.pow_pos hk)
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨x, Nat.pos_of_ne_zero hx⟩
  have marks (j : Fin (t+1)) := hu (j.val / k^8)
    ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr ((Nat.le_of_lt_succ j.isLt).trans_lt ht))
  have charges (j : Fin (t+1)) (x : X) :=
    ChargeGrid.charge_bounds D ω (SampleTree.depth k) hd hb hk hX
      (y (batchIndex k j)).1 x (marks j).1 (marks j).2
  have size : Fintype.card L * k^8 ≤ k^10 := by
    refine (Nat.mul_le_mul_right _ hL).trans ?_
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right hk (by decide)
  dsimp only
  intro p hp
  rw [E.batched_play D ω v hk ht y q live]
  refine E.upper (prefixData D ω v t y q) (prefix_live D ω v y q live)
    (by rw [prefix_capacity]; exact ht) p (u (t / k^8)).2 hd hb hk bounds hX rfl
    (prefix_capacity D ω v y q).le size rfl rfl (marks (Fin.last t)).1 ?_
    (fun x ↦ (charges (Fin.last t) x).1) (fraction_nonneg _ _) ?_
    (prefix_mass D ω v hk ht y q total) hp
  · intro j x
    exact (abs_of_nonneg (charges j x).2.2.1).le.trans (charges j x).2.2.2
  · intro x hx
    have zero : q x = 0 := Nat.eq_zero_of_not_pos fun h ↦ hx (mem_filter.mpr ⟨mem_univ x, h⟩)
    change fraction (k^24) q x = 0
    simp [fraction, zero]

end Engine
end OnlineMetricMatching.PathAllocation.SampleService
