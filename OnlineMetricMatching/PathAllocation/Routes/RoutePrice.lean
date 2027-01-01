module

public import OnlineMetricMatching.PathAllocation.Routes.RoutePriceData

/-!
# Ordinary row charges as lift terms

`rowPrices_term` identifies a coupled count contribution on an occupied slot.
`rowPrices_sum_term` removes the padding and gives the ordinary edge sum in
the lift value. Both apply before and after the row decrement.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C Ω : Type*} {N n : ℕ} [Fintype Ω]

private theorem tail_sum (β l b r : ℝ) (hr : r ≠ 0) (p : ℕ → ℝ) (n : ℕ) :
    (l * b - (1 - l) * r) * (∑ i ∈ range n, p i) +
      l * r * (100 / β * (∑ i ∈ range n, Real.binEntropy (p i)) +
        β * psi (b / r) * ∑ i ∈ range n, p i * (1 - p i)) =
    l * r * (∑ i : Fin n, tailValue β (p i.val, b / r)) -
      (1 - l) * r * ∑ i : Fin n, p i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ tailValue β (p i, b / r)),
    Fin.sum_univ_eq_sum_range p]
  simp only [tailValue, sum_add_distrib, ← mul_sum]
  linear_combination -l * (∑ i ∈ range n, p i) * mul_div_cancel₀ b hr

variable [Fintype X] [Nonempty X] (H : RouteTree X C N)
  (S : Finset X) (hS : S.Nonempty) (x : X) (f : H.Vertex → ℝ)
  (hf : PriceLip H.dist f) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1)
  (T : LiftTree H.Vertex (Fin n)) (hroot : T.root = H.root)
  (hparent : T.parent = H.parent) (hlen : T.len = H.len)

include hroot hparent hlen in
/-- A valid slot contributes the lift term with precisely its strict-ancestor discount.
The tail at index i is the probability of a count strictly greater than i. -/
theorem rowPrices_term (β : ℝ) (e : Fin N × H.Vertex) (he : H.ht e.2 = e.1.val)
    {u : ℝ} (c : RowCharge.Coupling Ω n u) (a : Ω → ℕ)
    (ht : ∀ i : Fin n, T.tail e.2 i = c.tail a i.val) :
    (H.rowPrices S hS x f hf ρ hρ).term β e c a =
      T.term β (ρ ^ (H.lost S e.2).card) (H.rowExtension S hS f) e.2 := by
  have hv : e.2 ∈ T.edges := by
    simp [LiftTree.edges, hroot, H.ne_root, he]
  rw [RowCharge.Prices.term, RowCharge.Prices.slope, H.rowPrices_disc,
    LiftTree.term, LiftTree.mean_edge hv]
  simp only [LiftTree.slope, hparent, hlen, ht, RowCharge.Coupling.entropy,
    RowCharge.Coupling.variance, rowPrices, slotGap, he, ite_true, len]
  exact tail_sum _ _ _ _ (by positivity) _ _

/-- A padded count with zero upper tails contributes nothing, even though its
slot retains the level's positive length. -/
theorem rowPrices_zero (β : ℝ) (e : Fin N × H.Vertex) {u : ℝ}
    (c : RowCharge.Coupling Ω n u) (a : Ω → ℕ)
    (hz : ∀ i < n, c.tail a i = 0) :
    (H.rowPrices S hS x f hf ρ hρ).term β e c a = 0 := by
  have vanish (F : ℝ → ℝ) (hF : F 0 = 0) : ∑ i ∈ range n, F (c.tail a i) = 0 :=
    sum_eq_zero fun i hi ↦ by rw [hz i (mem_range.mp hi), hF]
  simp only [RowCharge.Prices.term, RowCharge.Coupling.entropy, RowCharge.Coupling.variance]
  rw [vanish (fun p ↦ p) rfl, vanish Real.binEntropy Real.binEntropy_zero,
    vanish (fun p ↦ p * (1 - p)) (by simp)]
  simp

include hroot in
/-- Exchange a zero-padded sum with the lift's edge sum for any common root. -/
theorem sum_slots_edges (F : Fin N × H.Vertex → ℝ)
    (hz : ∀ e, H.ht e.2 ≠ e.1.val → F e = 0) :
    ∑ e, F e = ∑ v ∈ T.edges, F (H.slot v) := by
  rw [H.sum_slots F hz]
  exact sum_congr (by ext; simp [LiftTree.edges, hroot]) fun _ _ ↦ rfl

include hroot hparent hlen in
/-- With matching edge tails and zero padding, summing over the rectangular
array gives exactly the ordinary part of the lift's nonroot sum. -/
theorem rowPrices_sum_term (β : ℝ) {u : Fin N × H.Vertex → ℝ}
    (c : ∀ e, RowCharge.Coupling Ω n (u e)) (a : Fin N × H.Vertex → Ω → ℕ)
    (ht : ∀ v, H.ht v < N → ∀ i : Fin n,
      T.tail v i = (c (H.slot v)).tail (a (H.slot v)) i.val)
    (hz : ∀ e, H.ht e.2 ≠ e.1.val → ∀ i < n, (c e).tail (a e) i = 0) :
    ∑ e, (H.rowPrices S hS x f hf ρ hρ).term β e (c e) (a e) =
      ∑ v ∈ T.edges, T.term β (ρ ^ (H.lost S v).card) (H.rowExtension S hS f) v := by
  rw [H.sum_slots_edges T hroot _
    (fun e he ↦ H.rowPrices_zero S hS x f hf ρ hρ β e _ _ (hz e he))]
  refine sum_congr rfl fun v hv ↦ ?_
  have h : H.ht v < N := by simpa [LiftTree.edges, hroot, H.ne_root] using hv
  exact H.rowPrices_term S hS x f hf ρ hρ T hroot hparent hlen β (H.slot v)
    (H.slot_height h).symm _ _ (ht v h)

end OnlineMetricMatching.PathAllocation.RouteTree
