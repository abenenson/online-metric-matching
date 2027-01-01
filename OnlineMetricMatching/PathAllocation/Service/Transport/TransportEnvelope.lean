module

public import OnlineMetricMatching.PathAllocation.Service.Transport.Transport

/-!
# Transport comparisons from upper bounds

`Trace.Valid.comparison_of_bound_preShrink` propagates an upper bound through pooling
and service, retaining the last pooled support. `Trace.Valid.comparison_of_bound` also
allows a terminal test on empty support. Neither requires a maximizing price.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.Transport
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {d : X → X → ℝ} {D : ℝ}

/-- Distance to the target realizes the full movement because each row either
stays put or goes directly to the target. -/
theorem pool_distance_change (hd : Geometry d D) (G : ℕ) (T : Plan X) (b : X) :
    value G (row T) (fun i ↦ d i b) -
      value G (row (pool G T b)) (fun i ↦ d i b) = movement d G T b := by
  rw [pool_value]
  unfold movement value
  rw [← sub_div, ← sum_sub_distrib]
  refine congrArg (· / (G : ℝ)) (sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_sub]
  by_cases hi : row T i < G <;> simp [route, hi, hd.self]

namespace Trace.Valid

variable {r : Trace X} {G N : ℕ} {q : X → ℕ} {x : ℕ → X} {err : ℕ → ℝ} {charges : ℝ}

/-- Each step pays exactly the movement, adds the error and deducts half the
virtual cost. Shrink only when another request is about to be served. -/
theorem comparison_of_bound_preShrink (h : r.Valid G N q) (hd : Geometry d D)
    (hG : 0 < G) (hq : ∑ i, q i = G * N) (Bound : ℕ → Finset X → (X → ℝ) → ℝ → Prop)
    (start : Bound 0 (live (diagonal q)) (fraction G q) 0)
    (finish : ∀ S p, Bound N S 0 p → -charges ≤ p)
    (pooling : ∀ t, t < N → ∀ (T : Plan X) b p, Target G T b →
      Bound t (live T) (fraction G (row T)) p →
      Bound t (live (pool G T b)) (fraction G (row (pool G T b))) (p + movement d G T b))
    (shrink : ∀ t, t < N → ∀ S S' z p, S' ⊆ S → Bound t S z p → Bound t S' z p)
    (service : ∀ t, t < N →
      let P := pool G (r.plan t) (r.target t)
      ∀ p, (∀ i ∈ live P, G ≤ row P i) → Bound t (live P) (fraction G (row P)) p →
        Bound (t + 1) (live P) (fraction G (row P) - fraction G (r.service t))
          (p + err t - cost d G (x t) (r.service t) / 2)) :
    ∃ p pooled, r.Comparison d G N x err p pooled charges := by
  let p : ℕ → ℝ := Nat.rec 0 fun t v ↦
    v + r.moves d G t + err t - cost d G (x t) (r.service t) / 2
  let pooled (t : ℕ) := p t + r.moves d G t
  have stock (t : ℕ) (ht : t ≤ N) : (∑ i, row (r.plan t) i) + t * G = N * G := by
    rw [marginal_total, h.stock t ht, hq, mul_comm]
  have inv (t : ℕ) (ht : t ≤ N) :
      ∃ S, live (r.plan t) ⊆ S ∧ Bound t S (fraction G (row (r.plan t))) (p t) := by
    induction t with
    | zero =>
      refine ⟨_, Subset.rfl, ?_⟩
      rw [h.initial, diagonal_row]
      exact start
    | succ t ih =>
      obtain ⟨S, hs, hb⟩ := ih (Nat.le_of_lt ht)
      have step := h.step t ht
      have enough : G ≤ ∑ i, row (r.plan t) i := by
        have hm := (mul_le_mul_iff_left₀ hG).mpr ht
        rw [Nat.succ_mul, ← stock t (Nat.le_of_lt ht)] at hm
        omega
      have before := shrink t ht _ _ _ _ hs hb
      have after := service t ht _ (pool_floor step.target enough)
        (pooling t ht _ _ _ step.target before)
      have balance : fraction G (row (pool G (r.plan t) (r.target t))) -
          fraction G (r.service t) = fraction G (row (r.plan (t + 1))) := by
        funext i
        simp only [Pi.sub_apply, fraction, ← step.virtual, Nat.cast_add, add_div,
          add_sub_cancel_right]
      rw [balance] at after
      exact ⟨_, step.shrink, after⟩
  refine ⟨p, pooled, le_rfl, ?_, ?_, ?_⟩
  · obtain ⟨S, _, hb⟩ := inv N le_rfl
    have empty : fraction G (row (r.plan N)) = 0 := by
      have zero : ∑ i, row (r.plan N) i = 0 := by
        have := stock N le_rfl
        omega
      funext i
      have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp zero i (mem_univ i)
      simp [fraction, hi]
    rw [empty] at hb
    exact finish S _ hb
  · intro t _
    let f (i : X) := d i (r.target t)
    refine ⟨f, p t + value G (row (r.plan t)) f, ?_, ?_, ?_⟩
    · exact fun i j ↦ sub_le_iff_le_add.mpr (hd.triangle i j _)
    · unfold pooled Trace.moves
      rw [← pool_distance_change hd, ← add_sub_assoc]
    · exact (add_sub_cancel_right _ _).le
  · intro t _
    change _ + (pooled t + err t - _) ≤ _
    rw [add_sub_cancel]

/-- When shrinking is valid through the horizon, it suffices to test empty support. -/
theorem comparison_of_bound (h : r.Valid G N q) (hd : Geometry d D)
    (hG : 0 < G) (hq : ∑ i, q i = G * N) (Bound : ℕ → Finset X → (X → ℝ) → ℝ → Prop)
    (start : Bound 0 (live (diagonal q)) (fraction G q) 0)
    (finish : ∀ p, Bound N ∅ 0 p → -charges ≤ p)
    (pooling : ∀ t, t < N → ∀ (T : Plan X) b p, Target G T b →
      Bound t (live T) (fraction G (row T)) p →
      Bound t (live (pool G T b)) (fraction G (row (pool G T b))) (p + movement d G T b))
    (shrink : ∀ t, t ≤ N → ∀ S S' z p, S' ⊆ S → Bound t S z p → Bound t S' z p)
    (service : ∀ t, t < N →
      let P := pool G (r.plan t) (r.target t)
      ∀ p, (∀ i ∈ live P, G ≤ row P i) → Bound t (live P) (fraction G (row P)) p →
        Bound (t + 1) (live P) (fraction G (row P) - fraction G (r.service t))
          (p + err t - cost d G (x t) (r.service t) / 2)) :
    ∃ p pooled, r.Comparison d G N x err p pooled charges := by
  exact h.comparison_of_bound_preShrink hd hG hq Bound start
    (fun S p hb ↦ finish p (shrink N le_rfl S ∅ 0 p (empty_subset _) hb))
    pooling (fun t ht ↦ shrink t ht.le) service

end Trace.Valid

end OnlineMetricMatching.PathAllocation.Transport
