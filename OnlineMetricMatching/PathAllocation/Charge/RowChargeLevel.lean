module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeCell
public import OnlineMetricMatching.PathAllocation.Charge.RowChargePrice
public import OnlineMetricMatching.PathAllocation.Charge.RowChargeReference

/-!
# Summation over the cells of one level

`Level.bill_le` separates the home bin entropy from the conditional entropy
in each other cell. Only the former pays a budget per bin. The latter uses
a bound on the sum of the offer weights at this scale.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RowCharge

variable {Y V A K : Type*} [Fintype Y] [Fintype V] [Fintype A] [Fintype K]

/-- Probability of a name under a finite map. -/
def Law.prob (μ : Law Y) (f : Y → V) (v : V) :=
  μ.avg fun y ↦ if f y = v then 1 else 0

omit [Fintype V] in
theorem Law.unit (μ : Law Y) (f : Y → V) (v : V) :
    μ.prob f v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun y _ ↦ mul_nonneg (μ.nn y)
    (by by_cases h : f y = v <;> simp [h]), ?_⟩
  exact (sum_le_sum fun y _ ↦ by by_cases h : f y = v <;> simp [h, μ.nn y]).trans_eq μ.total

theorem Law.project (μ : Law Y) (f : Y → V) (w : V → ℝ) :
    ∑ v, w v * μ.prob f v = μ.avg (fun y ↦ w (f y)) := by
  unfold prob
  rw [μ.swap]
  simp

theorem Law.sum_prob (μ : Law Y) (f : Y → V) : ∑ v, μ.prob f v = 1 := by
  simpa [avg, μ.total] using μ.project f (fun _ ↦ 1)

/-- No name is used at zero physical distance. -/
def Law.bin (μ : Law Y) (bins : Y → Option A) (a : A) := μ.prob bins (some a)

/-- A common offer table at a scale. The index k ranges over both families
of distance offers. Missing offers have weight zero. -/
structure Level (Y V A K : Type*) [Fintype V] [Fintype K] (x : Y) (bins : Y → Option A)
    (W : ℝ) where
  r : ℝ
  radius : 0 ≤ r
  cell : Y → V
  localBin : ∀ y, bins y = none → cell y = cell x
  weight : A → K → ℝ
  budget : A → K → ℝ
  nn : ∀ a k, 0 ≤ weight a k
  large : ∀ a k, r ≤ budget a k
  limit : ∀ a, ∑ k, weight a k ≤ W
  ref : V → ℝ
  ref_nn : ∀ v, 0 ≤ ref v
  ref_sum : ∑ v, ref v ≤ 1
  ref_pos : ∀ y, 0 < ref (cell y)

namespace Level

variable {x : Y} {bins : Y → Option A} {W : ℝ} (l : Level Y V A K x bins W) (μ : Law Y)

/-- Probability that the cell membership bit flips. -/
def cross (v : V) := if v = l.cell x then 1 - μ.prob l.cell v else μ.prob l.cell v

/-- Bin event for this offer, restricted to the target cell away from home. -/
def event (v : V) (a : A) :=
  if v = l.cell x then μ.bin bins a
  else μ.prob (fun y ↦ (l.cell y, bins y)) (v, some a)

/-- The first index is the crossing offer. -/
def offers (v : V) : Offers (Unit ⊕ A × K) where
  weight := Sum.elim (fun _ ↦ 1) (fun i ↦ l.weight i.1 i.2)
  budget := Sum.elim (fun _ ↦ l.r) (fun i ↦ l.budget i.1 i.2)
  prob := Sum.elim (fun _ ↦ l.cross μ v) (fun i ↦ l.event μ v i.1)

/-- Weighted budgets counted once per parameter choice. -/
def F (a : A) := ∑ k, l.weight a k * l.budget a k

omit [Fintype A] [Fintype Y] in
theorem F_nn (a : A) : 0 ≤ l.F a :=
  sum_nonneg fun k _ ↦ mul_nonneg (l.nn a k) (l.radius.trans (l.large a k))

omit [Fintype A] in
theorem cross_unit (v : V) : l.cross μ v ∈ Set.Icc (0 : ℝ) 1 := by
  have h := μ.unit l.cell v
  unfold cross
  split
  · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  exact h

omit [Fintype A] in
theorem event_unit (v : V) (a : A) : l.event μ v a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold event Law.bin
  split <;> exact μ.unit _ _

omit [Fintype A] in
/-- A bin pays for its home cell and at most one further cell per outcome. -/
theorem event_sum (a : A) : ∑ v, l.event μ v a ≤ 2 * μ.bin bins a := by
  let j := fun v ↦ μ.prob (fun y ↦ (l.cell y, bins y)) (v, some a)
  have hj : ∑ v, j v = μ.bin bins a := by
    simp only [j, Law.bin, Law.prob, Law.avg]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases h : bins y = some a <;> simp [h, Prod.mk.injEq]
  calc
    _ ≤ ∑ v, ((if v = l.cell x then μ.bin bins a else 0) + j v) := by
      refine sum_le_sum fun v _ ↦ ?_
      unfold event
      split
      · exact le_add_of_nonneg_right (μ.unit _ _).1
      simp [j]
    _ = _ := by rw [sum_add_distrib, hj]; simp [two_mul]

private theorem away_sum (v : V) (h : v ≠ l.cell x) :
    ∑ a, l.event μ v a = μ.prob l.cell v := by
  simp only [event, ite_eq_right h, Law.prob, Law.avg]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_ne (bins y) none with he|he
  · simp [he, l.localBin y he, Ne.symm h]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp he
  by_cases hv : l.cell y = v <;> simp [ha, hv]

omit [Fintype A] in
/-- Sum of binary entropies under the reference law. -/
theorem reference :
    ∑ v, binEntropy (μ.prob l.cell v) ≤ 2 * μ.avg (fun y ↦ loss (l.ref (l.cell y))) := by
  have h : ∀ v, 0 < μ.prob l.cell v → 0 < l.ref v := by
    intro v hv
    by_cases he : ∃ y, l.cell y = v
    · obtain ⟨y,rfl⟩ := he
      exact l.ref_pos y
    push Not at he
    simp [Law.prob, Law.avg, he] at hv
  have h' := binary_reference _ _ (fun v ↦ (μ.unit l.cell v).1)
    (μ.sum_prob l.cell) l.ref_nn l.ref_sum h
  simpa only [← μ.project l.cell (fun v ↦ loss (l.ref v)), mul_comm] using h'

omit [Fintype A] in
private theorem bin_cost (v : V) (a : A) :
    ∑ k, l.weight a k * (l.event μ v a * l.budget a k + l.r * negMulLog (l.event μ v a)) ≤
      l.F a * l.event μ v a +
      (if v = l.cell x then l.F a * negMulLog (μ.bin bins a)
       else W * l.r * negMulLog (l.event μ v a)) := by
  simp only [mul_add, sum_add_distrib, F, sum_mul]
  apply add_le_add
  · exact sum_le_sum fun k _ ↦ le_of_eq (by ring)
  have h := l.event_unit μ v a
  have hn := negMulLog_nonneg h.1 h.2
  split_ifs with hv
  · rw [show μ.bin bins a = l.event μ v a by simp [event, hv]]
    exact sum_le_sum fun k _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (l.large a k) (l.nn a k)) hn
  rw [← sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (l.limit a) (mul_nonneg l.radius hn)

private theorem cell_cost {M : ℝ} (hm : 1 ≤ M) (hn : (Fintype.card A : ℝ) ≤ M)
    (hw : 0 ≤ W) (v : V) :
    (l.offers μ v).bill l.r ≤
      (∑ a, l.F a * l.event μ v a) +
      (if v = l.cell x then ∑ a, l.F a * negMulLog (μ.bin bins a) else 0) +
      (1 + W * log M) * (l.r * l.cross μ v) +
      (1 + W) * (l.r * binEntropy (μ.prob l.cell v)) := by
  have hc : negMulLog (l.cross μ v) ≤ binEntropy (μ.prob l.cell v) := by
    apply (entropy_le_binary (l.cross_unit μ v)).trans_eq
    unfold cross
    split <;> simp
  have h := sum_le_sum (s := univ) fun a _ ↦ l.bin_cost μ v a
  rw [sum_add_distrib] at h
  unfold Offers.bill
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [offers, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, one_mul]
  have hc' := mul_le_mul_of_nonneg_left hc l.radius
  by_cases hv : v = l.cell x
  · simp only [ite_eq_left hv] at h ⊢
    have hu := μ.unit l.cell v
    linarith only [hc',h,mul_nonneg (mul_nonneg hw (log_nonneg hm))
      (mul_nonneg l.radius (l.cross_unit μ v).1), mul_nonneg hw
        (mul_nonneg l.radius (binEntropy_nonneg hu.1 hu.2))]
  simp only [ite_eq_right hv, ← mul_sum] at h ⊢
  have h' := bin_entropy _ (fun a ↦ (l.event_unit μ v a).1) (μ.unit l.cell v)
    (l.away_sum μ v hv) (zero_lt_one.trans_le hm) hn
  have he : μ.prob l.cell v = l.cross μ v := by simp [cross, hv]
  rw [he] at h' hc' ⊢
  linarith only [hc', h, mul_le_mul_of_nonneg_left h' (mul_nonneg hw l.radius)]

/-- Sum of crossing distances at this scale. -/
def travel := ∑ v, l.r * l.cross μ v

/-- Sum of length-weighted binary entropies at this scale. -/
def uncertainty := ∑ v, l.r * binEntropy (μ.prob l.cell v)

/-- All offer families together, before linearizing the losses. -/
theorem bill_le {M : ℝ} (hm : 1 ≤ M) (hn : (Fintype.card A : ℝ) ≤ M) (hw : 0 ≤ W) :
    ∑ v, (l.offers μ v).bill l.r ≤
      2 * (∑ a, l.F a * (μ.bin bins a + negMulLog (μ.bin bins a))) +
      (1 + W * log M) * l.travel μ + (1 + W) * l.uncertainty μ := by
  apply (sum_le_sum fun v _ ↦ l.cell_cost μ hm hn hw v).trans
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_comm]
  simp only [← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte, travel, uncertainty]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hu := μ.unit bins (some a)
  have hl : 0 ≤ negMulLog (μ.bin bins a) := negMulLog_nonneg hu.1 hu.2
  linarith only [mul_le_mul_of_nonneg_left (l.event_sum μ a) (l.F_nn a),
    mul_nonneg (l.F_nn a) hl]

end Level
end OnlineMetricMatching.PathAllocation.RowCharge
