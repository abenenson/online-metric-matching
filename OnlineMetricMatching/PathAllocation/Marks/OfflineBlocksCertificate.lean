module

public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarks

/-!
# The registration certificate for a permutation of auxiliary labels
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

/-- Comparison cost plus the auxiliary cost of all removed starts. -/
def budget (x y : Fin n → X) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (U : Finset (Fin n)) : ℝ :=
  (∑ i, dist (x i) (y (π i))) + ∑ i ∈ Uᶜ, a i

/-- Active blocks start at U. The complement consists of removed starts. The length
array retains discarded components at their last start. The fields level and recipient
are used on positive active blocks, and l records the level at removal. -/
structure Certificate (x y : Fin n → X) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (K : ℝ) (D : ℕ) (B : Fin (D + 1) → Fin n → Finset (Fin n)) where
  U : Finset (Fin n)
  p : Equiv.Perm (Fin n)
  w : Fin n → ℝ
  level : Fin n → Fin (D + 1)
  recipient : Fin n → Fin n
  s : Fin n → ℝ
  b : Fin n → Fin n
  t : Fin n → ℝ
  l : Fin n → Fin (D + 1)
  fixed : ∀ i ∉ U, p i = i
  unused : ∀ i, b i ≠ i → w i = 0
  nonneg : ∀ i, 0 ≤ w i
  length_sum : (∑ i, w i) ≤ budget x y a π U
  endpoint : ∀ i ∈ U, dist (x i) (y (p i)) ≤ w i
  eligible : ∀ i ∈ U, 0 < w i → markEligible x a K B (level i) i (recipient i)
  scale : ∀ i ∈ U, 0 < w i →
    2 ^ (level i).val ≤ w i ∧ w i < 8 * 2 ^ (level i).val
  inj : Set.InjOn recipient {i | i ∈ U ∧ 0 < w i}
  score_nonneg : ∀ i, 0 ≤ s i
  score_sum : (∑ i, s i) ≤ (D + 2 : ℝ) * budget x y a π U
  offset : ∀ i ∉ U, 0 ≤ t i ∧ t i ≤ w (b i)
  cover : ∀ i ∉ U, 2 ^ (l i).val ≤ w (b i)
  close : ∀ i ∉ U, ∀ j ∉ U, b i = b j → dist (x i) (x j) ≤ |t i - t j|
  charge : ∀ i ∉ U, 0 < a i →
    a i ≤ K⁻¹ ^ 10 * s i ∨
      (a i < K⁻¹ ^ 10 * 2 ^ (l i).val ∧
        ∀ j, i ∈ B (l i) j → 2 ^ (l i).val < 4 * s j)

end OnlineMetricMatching.PathAllocation.OfflineMarks
