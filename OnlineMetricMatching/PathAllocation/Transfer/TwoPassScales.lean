module

public import OnlineMetricMatching.PathAllocation.Transfer.Reduction

/-!
# Scales for the two runs

The working logarithms have different bases and ceilings. `scales` compares
them with the natural logarithms in the target. `eventually_small` absorbs
any fixed power of the secondary logarithm into the marking denominator.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TwoPass

open Real Filter

/-- Natural logarithm factor of the target. -/
def star (k : ℕ) : ℝ := 10 + log k

/-- Secondary factor of the target. -/
def ell (k : ℕ) : ℝ := 1 + log (star k)

/-- Hierarchy parameter. -/
def K (k : ℕ) : ℝ := 10 + (⌈logb 2 k⌉₊ : ℝ)

/-- Marking parameter. -/
def K₀ (k : ℕ) : ℝ := 10 + (⌈2 * logb 2 k⌉₊ : ℝ)

/-- Secondary factor of the primitive. -/
def L (k : ℕ) : ℝ := 1 + (⌈logb 2 (K k)⌉₊ : ℝ)

/-- All comparisons used to change scales, with absolute constants. -/
structure Scales (k : ℕ) : Prop where
  star_one : 1 ≤ star k
  star_K : star k ≤ K k
  K_mark : K k ≤ K₀ k
  mark_star : K₀ k ≤ 4 * star k
  ell_one : 1 ≤ ell k
  ell_L : ell k ≤ L k
  L_ell : L k ≤ 10 * ell k
  log_mark : 1 + log (K₀ k) ≤ 4 * ell k

variable {k : ℕ}

private lemma binary {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ logb 2 x ∧ logb 2 x ≤ 2 * log x := by
  have hn := log_nonneg hx
  have ht : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [logb, le_div_iff₀ ht, div_le_iff₀ ht]
  constructor <;> nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- The comparisons hold even at one copy. -/
theorem scales (hk : 1 ≤ k) : Scales k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := log_nonneg hk'
  obtain ⟨ha, hb⟩ := binary hk'
  have hz := hn.trans ha
  have hs : 1 ≤ star k := by unfold star; linarith
  have hK : star k ≤ K k := add_le_add_right (ha.trans (Nat.le_ceil _)) _
  have h0 : K k ≤ K₀ k := by
    unfold K K₀
    gcongr
    linarith
  have hu : K₀ k ≤ 4 * star k := by
    unfold K₀ star
    linarith [Nat.ceil_lt_add_one (mul_nonneg zero_le_two hz)]
  have hp := zero_lt_one.trans_le hs
  have he : 1 ≤ ell k := le_add_of_nonneg_right (log_nonneg hs)
  have hm : 1 + log (K₀ k) ≤ 4 * ell k := by
    have h := log_le_log (hp.trans_le (hK.trans h0)) hu
    rw [log_mul (by norm_num) hp.ne'] at h
    unfold ell
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4), log_nonneg hs]
  obtain ⟨hc, hd⟩ := binary (hs.trans hK)
  refine ⟨hs, hK, h0, hu, he, ?_, ?_, hm⟩
  · exact add_le_add_right ((log_le_log hp hK).trans (hc.trans (Nat.le_ceil _))) _
  · have hz' := (log_nonneg (hs.trans hK)).trans hc
    unfold L
    linarith [Nat.ceil_lt_add_one hz', log_le_log (hp.trans_le hK) h0]

/-- After a threshold depending only on the primitive exponent, the cost
of the simulation times the marking discount has bounded coefficient. -/
theorem eventually_small (e : ℕ) :
    ∀ᶠ k : ℕ in atTop, L k ^ e ≤ K₀ k ^ 3 := by
  have ht : Tendsto star atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show log (k : ℝ) ≤ star k by unfold star; linarith)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ho := (isLittleO_pow_log_id_atTop (n := e)).def
    (show (0 : ℝ) < (20 ^ e : ℝ)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 1, ht.eventually ho,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with k hk h hlog
  change 1 ≤ log (star k) at hlog
  have s := scales hk
  have hs := zero_le_one.trans s.star_one
  have hm := s.star_K.trans s.K_mark
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hs,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hlog) e)] at h
  have hl : L k ≤ 20 * log (star k) := by
    apply s.L_ell.trans
    unfold ell
    linarith
  calc
    _ ≤ (20 * log (star k)) ^ e :=
      pow_le_pow_left₀ (zero_le_one.trans (s.ell_one.trans s.ell_L)) hl _
    _ ≤ star k := by
      rw [mul_pow, mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 20 ^ e),
        div_eq_inv_mul]
      exact h
    _ ≤ K₀ k ^ 3 := hm.trans (le_self_pow₀ (s.star_one.trans hm) (by decide))

/-- Distance term of (10), including its value zero on local assignments. -/
def loss (d r : ℝ) : ℝ := d * (1 + max 0 (log (d / r)))

/-- Exceptional length in (16). -/
def exceptional {n : ℕ} (k : ℕ) (d r : Fin n → ℝ) : ℝ :=
  ∑ i with K₀ k ^ 18 * r i < d i, d i

/-- A lower bound on marks and the diameter bound give a cubic ratio. -/
theorem loss_le (hk : 1 ≤ k) {d r : ℝ} (hd : 0 ≤ d) (hu : d ≤ (k : ℝ) ^ 2)
    (hr : 1 / (k : ℝ) ≤ r) : loss d r ≤ 3 * K₀ k * d := by
  rcases hd.eq_or_lt with he | hp
  · simp [← he, loss]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos := zero_lt_one.trans_le hk'
  have hrat := div_le_div₀ (by positivity) hu (by positivity) hr
  rw [one_div, div_inv_eq_mul, ← pow_succ] at hrat
  have hl := log_le_log (div_pos hp ((by positivity : (0 : ℝ) < 1 / k).trans_le hr)) hrat
  rw [log_pow] at hl
  norm_num at hl
  have s := scales hk
  have h := s.star_K.trans s.K_mark
  unfold star at h
  unfold loss
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ hd
  have hn := log_nonneg hk'
  rw [← le_sub_iff_add_le']
  exact max_le (by linarith) (by linarith)

/-- Below the marking cutoff the logarithm costs only a secondary factor. -/
theorem loss_covered (hk : 1 ≤ k) {d r : ℝ} (hd : 0 ≤ d)
    (hr : 0 < r) (hc : d ≤ K₀ k ^ 18 * r) : loss d r ≤ 72 * ell k * d := by
  rcases hd.eq_or_lt with he | hp
  · simp [← he, loss]
  have s := scales hk
  have hl := log_le_log (div_pos hp hr) ((div_le_iff₀ hr).mpr hc)
  rw [log_pow] at hl
  norm_num at hl
  unfold loss
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ hd
  rw [← le_sub_iff_add_le']
  exact max_le (by linarith [s.ell_one]) (by linarith [s.log_mark])

/-- Sum the two bounds, paying the coarse logarithm only on exceptional length. -/
theorem loss_sum {n : ℕ} (hk : 1 ≤ k) (d r : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ (k : ℝ) ^ 2)
    (hr : ∀ i, 1 / (k : ℝ) ≤ r i) :
    ∑ i, loss (d i) (r i) ≤
      72 * ell k * (∑ i, d i) + 3 * K₀ k * exceptional k d r := by
  have he := zero_le_one.trans (scales hk).ell_one
  rw [exceptional, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact (loss_le hk (hd i) (hu i) (hr i)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (hd i)))
  · rename_i hi
    rw [mul_zero, add_zero]
    exact loss_covered hk (hd i) ((by positivity : (0 : ℝ) < 1 / k).trans_le (hr i))
      (le_of_not_gt hi)

end OnlineMetricMatching.PathAllocation.TwoPass
