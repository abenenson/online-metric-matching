module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeLevel

/-!
# Marked charges and dyadic reference weights

`bin_tangent` makes the bin charge linear in the row law.
`referenceLaw` splits a geometric mixture over the cells meeting the dyadic
balls. The final ball covers the space, so all remaining terms use its law.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RowCharge

variable {Y V A : Type*} [Fintype Y] [Fintype V] [Fintype A]

theorem Law.add (μ : Law Y) (f g : Y → ℝ) :
    μ.avg (fun y ↦ f y + g y) = μ.avg f + μ.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem Law.scale (μ : Law Y) (c : ℝ) (f : Y → ℝ) :
    μ.avg (fun y ↦ c * f y) = c * μ.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem Law.const (μ : Law Y) (c : ℝ) : μ.avg (fun _ ↦ c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem Law.nn_avg (μ : Law Y) {f : Y → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ μ.avg f :=
  sum_nonneg fun y _ ↦ mul_nonneg (μ.nn y) (h y)

/-- Tangency point determined by the distance scale and the mark. -/
def xi (a R : ℝ) := (1 / 64 : ℝ) * min (a / R) ((R / a) ^ 2)

theorem xi_mem {a R : ℝ} (ha : 0 < a) (hr : 0 < R) : 0 < xi a R ∧ xi a R ≤ 1 := by
  unfold xi
  refine ⟨by positivity, ?_⟩
  rcases le_total a R with h|h
  · have h' := (min_le_left (a / R) ((R / a) ^ 2)).trans ((div_le_one hr).mpr h)
    linarith
  have h' := (min_le_right (a / R) ((R / a) ^ 2)).trans
    (pow_le_one₀ (div_pos hr ha).le ((div_le_one ha).mpr h))
  linarith

/-- Variable part of a marked payment. -/
def binLoss (F ξ : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => F a * loss (ξ a)

/-- Linearization of the bin term, including its fixed payment. -/
theorem bin_tangent (μ : Law Y) (bins : Y → Option A) (F ξ : A → ℝ)
    (hf : ∀ a, 0 ≤ F a) (hx : ∀ a, 0 < ξ a) :
    ∑ a, F a * (μ.bin bins a + negMulLog (μ.bin bins a)) ≤
      (∑ a, ξ a * F a) + μ.avg (fun y ↦ binLoss F ξ (bins y)) := by
  rw [← μ.project bins (binLoss F ξ), Fintype.sum_option]
  simp only [binLoss, zero_mul, zero_add, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  unfold Law.bin
  linarith only [mul_le_mul_of_nonneg_left (tangent (μ.unit bins (some a)).1 (hx a)) (hf a)]

/-- Uniform weight on a nonempty collection of names. -/
def uniform (s : Finset V) (v : V) := if v ∈ s then (s.card : ℝ)⁻¹ else 0

omit [Fintype V] in
private lemma uniform_nn (s : Finset V) (v : V) : 0 ≤ uniform s v := by
  unfold uniform
  split <;> positivity

private lemma uniform_sum (s : Finset V) (h : s.Nonempty) : ∑ v, uniform s v = 1 := by
  unfold uniform
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr h).ne')

/-- Geometric law starting at radius index j with n further doublings. -/
def geometric (s : ℕ → Finset V) (j : ℕ) : ℕ → V → ℝ
  | 0 => uniform (s j)
  | n+1 => fun v ↦ 3 / 4 * uniform (s j) v + 1 / 4 * geometric s (j+1) n v

omit [Fintype V] in
private lemma geometric_nn (s : ℕ → Finset V) (j n : ℕ) (v : V) :
    0 ≤ geometric s j n v := by
  induction n generalizing j with
  | zero => exact uniform_nn _ _
  | succ n ih =>
    rw [geometric]
    exact add_nonneg (mul_nonneg (by norm_num) (uniform_nn _ _))
      (mul_nonneg (by norm_num) (ih _))

omit [Fintype V] in
private lemma geometric_pos (s : ℕ → Finset V) (j n : ℕ) (v : V) (h : v ∈ s (j+n)) :
    0 < geometric s j n v := by
  induction n generalizing j with
  | zero =>
    change v ∈ s j at h
    rw [geometric, uniform, ite_eq_left h]
    exact inv_pos.mpr (by exact_mod_cast (show 0 < (s j).card from card_pos.mpr ⟨v,h⟩))
  | succ n ih =>
    rw [geometric]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (uniform_nn _ _))
      (mul_pos (by norm_num) (ih (j+1) (by rwa [show j+1+n = j+(n+1) by omega])))

private lemma geometric_sum (s : ℕ → Finset V) (hs : ∀ j, (s j).Nonempty) (j n : ℕ) :
    ∑ v, geometric s j n v = 1 := by
  induction n generalizing j with
  | zero => exact uniform_sum _ (hs _)
  | succ n ih =>
    simp only [geometric, sum_add_distrib, ← mul_sum, uniform_sum _ (hs _), ih]
    norm_num

/-- Put the spare third at zero before splitting. Until the final ball the
geometric part contributes (1/2) (1/4)^j at index j. -/
def referenceLaw (s : ℕ → Finset V) (n : ℕ) (v : V) :=
  1 / 3 * uniform (s 0) v + 2 / 3 * geometric s 0 n v

/-- The reference hypotheses of a level follow from nonempty balls and
coverage of the names in use by the last one. -/
theorem reference_valid (s : ℕ → Finset V) (hs : ∀ j, (s j).Nonempty) (n : ℕ) :
    (∀ v, 0 ≤ referenceLaw s n v) ∧ (∑ v, referenceLaw s n v) = 1 ∧
      ∀ v ∈ s n, 0 < referenceLaw s n v := by
  refine ⟨fun v ↦ add_nonneg (mul_nonneg (by norm_num) (uniform_nn _ _))
    (mul_nonneg (by norm_num) (geometric_nn _ _ _ _)), ?_, fun v hv ↦ ?_⟩
  · simp only [referenceLaw, sum_add_distrib, ← mul_sum, uniform_sum _ (hs _),
      geometric_sum _ hs]
    norm_num
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (uniform_nn _ _))
    (mul_pos (by norm_num) (geometric_pos _ _ _ _ (by simpa using hv)))

end OnlineMetricMatching.PathAllocation.RowCharge
