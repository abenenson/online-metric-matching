module

public import OnlineMetricMatching.PathAllocation.Charge.RowChargeOffer

/-!
# Linear reference losses

`binary_reference` charges all the binary cell entropies at a level to twice
the reference loss. The complementary terms use the union bound in product form.
`bin_entropy` prices the joint probabilities inside one nonhome cell.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RowCharge

variable {V : Type*} [Fintype V]

theorem entropy_eq (p : ℝ) : negMulLog p = p * loss p := by
  unfold negMulLog loss
  ring

theorem entropy_le_binary {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    negMulLog p ≤ binEntropy p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact le_add_of_nonneg_right (negMulLog_nonneg (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))

omit [Fintype V] in
private lemma loss_complements (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s : Finset V) (h : ∑ i ∈ s, p i < 1) :
    ∑ i ∈ s, loss (1 - p i) ≤ loss (1 - ∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert a s ha ih =>
    rw [sum_insert ha] at h
    have hs := sum_nonneg (s := s) (fun i _ ↦ hp i)
    have h1 : 0 < 1 - p a := by linarith
    have h2 : 0 < 1 - ∑ i ∈ s, p i := by linarith [hp a]
    rw [sum_insert ha, sum_insert ha]
    apply (add_le_add le_rfl (ih (by linarith))).trans
    unfold loss
    rw [← neg_add, ← log_mul h1.ne' h2.ne']
    apply neg_le_neg
    exact log_le_log (by linarith) (by nlinarith [mul_nonneg (hp a) hs])

private lemma complements (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    ∑ i, negMulLog (1 - p i) ≤ ∑ i, negMulLog (p i) := by
  have hs (i : V) : ∑ j ∈ univ.erase i, p j = 1 - p i := by
    linarith [sum_erase_add univ p (mem_univ i)]
  calc
    _ = ∑ i, ∑ j, if j ≠ i then p j * loss (1 - p i) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [entropy_eq, ← sum_filter, ← sum_mul, ← hs i]
      rw [show univ.filter (fun j ↦ j ≠ i) = univ.erase i by ext; simp]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ ↦ ?_
      rw [entropy_eq, ← sum_filter, ← mul_sum]
      rcases (hp j).eq_or_lt with he|he
      · simp [← he]
      apply mul_le_mul_of_nonneg_left _ he.le
      rw [show univ.filter (fun i ↦ j ≠ i) = univ.erase j by ext; simp [ne_comm]]
      simpa only [hs, sub_sub_cancel] using loss_complements p hp (univ.erase j)
        (by rw [hs]; linarith)

/-- A subprobability code suffices. Padded cells may have zero reference
weight provided that they carry no destination mass. -/
theorem binary_reference (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∑ i, q i ≤ 1) (supp : ∀ i, 0 < p i → 0 < q i) :
    ∑ i, binEntropy (p i) ≤ 2 * ∑ i, p i * loss (q i) := by
  have hk : ∑ i, negMulLog (p i) ≤ ∑ i, (p i * loss (q i) + q i - p i) := by
    refine sum_le_sum fun i _ ↦ ?_
    rcases (hp i).eq_or_lt with he|he
    · simp [← he, hq i]
    exact tangent he.le (supp i he)
  rw [sum_sub_distrib, sum_add_distrib] at hk
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, sum_add_distrib]
  linarith [complements p hp h]

/-- Conditional entropy for bins of joint mass u, using a uniform code. -/
theorem bin_entropy (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) {u M : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (h : ∑ i, p i = u)
    (hM : 0 < M) (hn : (Fintype.card V : ℝ) ≤ M) :
    ∑ i, negMulLog (p i) ≤ binEntropy u + log M * u := by
  rcases hu.1.eq_or_lt with he|he
  · have hz : ∀ i, p i = 0 := fun i ↦ le_antisymm
      ((single_le_sum (fun j _ ↦ hp j) (mem_univ i)).trans_eq (h.trans he.symm)) (hp i)
    simp [hz, ← he]
  have ht := sum_le_sum (s := univ) fun i _ ↦ tangent (hp i) (div_pos he hM)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, h, sum_const, card_univ, nsmul_eq_mul,
    loss, log_div he.ne' hM.ne'] at ht
  have hle := mul_le_mul_of_nonneg_right hn (div_pos he hM).le
  rw [mul_div_cancel₀ _ hM.ne'] at hle
  have hb := entropy_le_binary hu
  rw [entropy_eq, loss] at hb
  linarith

end OnlineMetricMatching.PathAllocation.RowCharge
