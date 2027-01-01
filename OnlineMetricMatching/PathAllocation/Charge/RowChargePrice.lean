module

public import OnlineMetricMatching.PathAllocation.Charge.TailChange

/-!
# Prices after a row is inserted

`Prices.payment` charges the strict descendants of each dead ancestor to its
incoming edge. A live minimizer for the destination's extended price also
gives a candidate for half-price service at the request.
`Prices.ordinary` combines this with the coupled upper tails.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RowCharge

variable {Y E S Ω : Type*} [Fintype Y] [Fintype E] [Fintype Ω]

/-- The row law. -/
structure Law (Y : Type*) [Fintype Y] where
  mass : Y → ℝ
  nn : ∀ y, 0 ≤ mass y
  total : ∑ y, mass y = 1

/-- Expectation against the row law. -/
def Law.avg (μ : Law Y) (f : Y → ℝ) := ∑ y, μ.mass y * f y

theorem Law.mono (μ : Law Y) {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (μ.nn y)

/-- Move an edge sum through the row law. -/
theorem Law.swap (μ : Law Y) (w : E → ℝ) (a : E → Y → ℝ) :
    ∑ e, w e * μ.avg (a e) = μ.avg (fun y ↦ ∑ e, w e * a e y) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun e _ ↦ mul_left_comm _ _ _

/-- Edge data for a tree. The path indicator is one on the root-to-leaf path.
The strict dead ancestors are counted only on this path. The descendant
length and separation hypotheses are geometric, independent of prices. -/
structure Prices (Y E S : Type*) [Fintype E] where
  x : Y
  live : S → Y
  f : S → ℝ
  d : Y → Y → ℝ
  nonneg : ∀ y z, 0 ≤ d y z
  tri : ∀ y z, d x z ≤ d x y + d y z
  g : Y → ℝ
  extend : ∀ y, IsLeast (Set.range fun s ↦ f s + d y (live s)) (g y)
  half : ℝ
  service : IsLeast (Set.range fun s ↦ f s + d x (live s) / 2) half
  root : ℝ
  r : E → ℝ
  radius : ∀ e, 0 ≤ r e
  b : E → ℝ
  lip : ∀ e, -r e ≤ b e ∧ b e ≤ r e
  visit : E → Y → ℝ
  path : ∀ e y, visit e y = 0 ∨ visit e y = 1
  telescope : ∀ y, root + ∑ e, b e * visit e y = g y
  ρ : ℝ
  discount : 1 / 4 ≤ ρ ∧ ρ ≤ 1
  ancestors : E → Finset E
  dead : Y → Finset E
  inside : ∀ e y, visit e y = 1 → ancestors e ⊆ dead y
  below : ∀ y a, a ∈ dead y →
    ∑ e, (if a ∈ ancestors e then r e * visit e y else 0) ≤ r a / 3
  separates : ∀ y s, ∑ a ∈ dead y, r a ≤ d y (live s)

namespace Prices

variable (P : Prices Y E S)

/-- Discount on one edge. -/
def disc (e : E) := P.ρ ^ (P.ancestors e).card

section
omit [Fintype Y]
theorem range_disc (e : E) : P.disc e ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ P.ρ := by linarith [P.discount.1]
  exact ⟨pow_nonneg h _, pow_le_one₀ h P.discount.2⟩

/-- Linear coefficient of the remaining count. -/
def slope (e : E) := P.disc e * P.b e - (1 - P.disc e) * P.r e

private theorem error (e : E) (y : Y) :
    P.b e * P.visit e y - P.slope e * P.visit e y ≤
      2 * (1 - P.ρ) * ∑ a ∈ P.dead y,
        (if a ∈ P.ancestors e then P.r e * P.visit e y else 0) := by
  rcases P.path e y with h|h
  · simp [h]
  rw [h, mul_one, mul_one, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (P.inside e y h), sum_const, nsmul_eq_mul, mul_one]
  have hd : 1 - P.disc e ≤ (P.ancestors e).card * (1 - P.ρ) := by
    unfold disc
    linarith [one_add_mul_sub_le_pow (show -1 ≤ P.ρ by linarith [P.discount.1])
      (P.ancestors e).card]
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left (P.lip e).2 (sub_nonneg.mpr (P.range_disc e).2),
    mul_le_mul_of_nonneg_right hd (P.radius e)]

/-- The discount costs at most half the distance to any live leaf. -/
theorem discount_loss (y : Y) (s : S) :
    P.g y - (P.root + ∑ e, P.slope e * P.visit e y) ≤ P.d y (P.live s) / 2 := by
  rw [← P.telescope, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply (sum_le_sum fun e _ ↦ P.error e y).trans
  rw [← mul_sum, sum_comm]
  have h := sum_le_sum (P.below y)
  simp only [div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  have h' := mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right
    (P.separates y s) (by norm_num))) (show 0 ≤ 2 * (1 - P.ρ) by linarith [P.discount.2])
  exact h'.trans (by nlinarith [P.discount.1, P.nonneg y (P.live s)])

/-- Pointwise payment after extending the prices. -/
theorem payment (y : Y) :
    -(P.root + ∑ e, P.slope e * P.visit e y) ≤ -P.half + 2 * P.d P.x y := by
  obtain ⟨s,hs⟩ := (P.extend y).1
  have hh := P.service.2 (Set.mem_range_self s)
  dsimp only at hh hs
  linarith [P.discount_loss y s, P.tri y (P.live s), P.nonneg P.x y]

/-- One edge of the ordinary value, before or after the decrement. -/
def term {n : ℕ} {u : ℝ} (β : ℝ) (e : E) (c : Coupling Ω n u) (N : Ω → ℕ) :=
  P.slope e * (∑ i ∈ range n, c.tail N i) +
    P.disc e * P.r e * (100 / β * c.entropy N + β * psi (P.b e / P.r e) * c.variance N)

theorem term_change {n : ℕ} {u β : ℝ} (hb : 0 < β) (e : E)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (c : Coupling Ω n u) :
    P.term β e c c.post - P.term β e c c.pre ≤
      -(P.slope e * u) + (100 / β + 3 * β) * (P.r e * binEntropy u) := by
  have ht : P.b e / P.r e ∈ priceRange := by
    rcases (P.radius e).eq_or_lt with h|h
    · simp [priceRange, ← h]
    exact ⟨(le_div_iff₀ h).mpr (by linarith [(P.lip e).1]),
      (div_le_iff₀ h).mpr (by linarith [(P.lip e).2])⟩
  have hψ : psi (P.b e / P.r e) ≤ 3 := by
    unfold psi
    linarith [ht.2, sq_nonneg (P.b e / P.r e)]
  have hH := binEntropy_nonneg hu.1 hu.2
  obtain ⟨h₁,h₂⟩ := c.changes hu
  have h₃ := add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (show 0 ≤ 100 / β by positivity))
    ((mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 (mul_nonneg hb.le
      (psi_nonneg ht))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψ hb.le) hH))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (P.range_disc e).1 (P.radius e))
  have h₅ := mul_le_mul_of_nonneg_right (P.range_disc e).2
    (mul_nonneg (P.radius e) (mul_nonneg (show 0 ≤ 100 / β + 3 * β by positivity) hH))
  have h := c.drop
  rw [sum_sub_distrib] at h
  unfold term
  linarith only [h₄, h₅, congrArg (P.slope e * ·) h]

end

/-- Ordinary terms including the unit drop in the root coefficient. -/
theorem ordinary {n : ℕ} {β : ℝ} (hb : 0 < β) (μ : Law Y)
    (hu : ∀ e, μ.avg (P.visit e) ∈ Set.Icc (0 : ℝ) 1)
    (c : ∀ e, Coupling Ω n (μ.avg (P.visit e))) :
    -P.root + ∑ e, (P.term β e (c e) (c e).post - P.term β e (c e) (c e).pre) ≤
      -P.half + 2 * μ.avg (P.d P.x) +
        (100 / β + 3 * β) * ∑ e, P.r e * binEntropy (μ.avg (P.visit e)) := by
  apply (add_le_add le_rfl (sum_le_sum fun e _ ↦ P.term_change hb e (hu e) (c e))).trans
  rw [sum_add_distrib, sum_neg_distrib, μ.swap, ← mul_sum]
  have h := μ.mono P.payment
  simp only [Law.avg, mul_neg, mul_add, sum_add_distrib, sum_neg_distrib, ← sum_mul,
    μ.total, one_mul, mul_left_comm _ (2 : ℝ), ← mul_sum] at h
  unfold Law.avg
  linarith only [h]

end Prices
end OnlineMetricMatching.PathAllocation.RowCharge
