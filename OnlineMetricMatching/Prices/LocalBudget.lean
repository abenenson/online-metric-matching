module

public import OnlineMetricMatching.Prices.ExpectedCrossings

/-!
# From price increments to the local weight

The budget holds pointwise on the entire cube. Hence it can be used both in
the interior expectation and after any coordinate is fixed at its upper endpoint. The tree rule
applies this bound to the schedule supplied by the children.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree.Plan
open Finset Function MeasureTheory
open scoped Classical

variable {S I X : Type} [Fintype S] [Fintype I] {m : ℕ} (P : Plan S m)
  (a : I → Arrival S) {M : ℝ}

/-- Pointwise bound on the schedule of increments. -/
def Budget (a : I → Arrival S) (M : ℝ) :=
  ∀ p : S → ℝ, (∀ i, p i ∈ Set.Icc (-1 : ℝ) 0) → ∑ i, (a i).inc p ≤ M

theorem sum_increment (h : Budget a M) {u : P.Cube → P.Cube} (hu : Measurable u) :
    ∑ i, P.increment (a i) u ≤ M := by
  have hi (i : I) := ((P.inc_obs (a i)).comp hu).integrable (Measure.pi P.law)
  unfold increment
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  simpa using integral_mono (integrable_finsetSum _ fun i _ ↦ hi i)
    (integrable_const M) (fun z ↦ h _ (P.price_range (u z)))

theorem sum_crossing (h : Budget a M) (hm : 0 ≤ M) (d : Fin m) :
    P.lottery.mean (fun p ↦ ∑ i, P.cross d (a i).s ((a i).out p)) ≤
      2 * ((d.val : ℝ) + 2) ^ 2 * rate (P.count d) * M := by
  let N := P.count d
  let B := rate N
  have hb : 0 < B := rate_pos (P.pos d)
  have hn : 1 ≤ N := P.pos d
  have he : N * density B 1 ≤ B :=
    (endpoint hn).trans (div_le_self hb.le (by linarith [Real.exp_one_gt_two]))
  have hface : ∑ i, ∑ c, P.increment (a i) (P.face d c) ≤ N * M := by
    rw [sum_comm]
    refine (sum_le_sum fun c _ ↦ P.sum_increment a h (u := P.face d c)
      measurable_update_left).trans_eq ?_
    simp [N]
  have ht := sum_le_sum (s := univ) fun i _ ↦ P.crossing (a i) d
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  have h₁ := mul_le_mul_of_nonneg_left (P.sum_increment a h measurable_id) hb.le
  have h₂ := mul_le_mul_of_nonneg_left hface (density_positive hb 1).le
  rw [Lottery.mean_sum]
  apply le_of_mul_le_mul_left _ (tilt_pos d.val)
  rw [show tilt d.val * (2 * ((d.val : ℝ) + 2) ^ 2 * rate N * M) = 2 * B * M by
    unfold tilt B; field_simp]
  exact ht.trans ((add_le_add h₁ h₂).trans (by linarith [mul_le_mul_of_nonneg_right he hm]))

/-- Local weight, with zero-based indices for depths 1 through m. -/
def weight : ℝ :=
  1 + ∑ d : Fin m, (1 / 2 : ℝ) ^ (d.val + 1) * (d.val + 2 : ℝ)^2 * rate (P.count d)

omit [Fintype S] in
theorem weight_ge : 1 ≤ P.weight := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (rate_pos (P.pos d)).le

variable [MetricSpace X] {D : ℝ} (v : S → X)

/-- Summed replacement cost, before the insertion charges. -/
theorem replacement_bound (h : Budget a M) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hg : ∀ i s, s ∈ (a i).pool →
      dist (v (a i).s) (v s) ≤
        ∑ d : Fin m, D * (1 / 2 : ℝ) ^ d.val * P.cross d (a i).s s) :
    P.lottery.mean (fun p ↦ ∑ i, dist (v (a i).s) (v ((a i).out p))) ≤
      4 * D * (P.weight - 1) * M := by
  calc
    _ ≤ P.lottery.mean (fun p ↦ ∑ d : Fin m, D * (1 / 2 : ℝ) ^ d.val *
        ∑ i, P.cross d (a i).s ((a i).out p)) := by
      apply Lottery.mono
      intro p
      simp only [mul_sum]
      rw [sum_comm (s := univ (α := Fin m))]
      exact sum_le_sum fun i _ ↦ hg i _ ((a i).out_spec p).1
    _ ≤ ∑ d : Fin m, D * (1 / 2 : ℝ) ^ d.val *
        (2 * (d.val + 2 : ℝ)^2 * rate (P.count d) * M) := by
      rw [Lottery.mean_sum]
      apply sum_le_sum
      intro d _
      rw [Lottery.mul]
      exact mul_le_mul_of_nonneg_left (P.sum_crossing a h hm d) (by positivity)
    _ = _ := by
      rw [weight, add_sub_cancel_left, mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

end OnlineMetricMatching.Tree.Plan
