module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsExpressions
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsWeights

/-!
# Reduced rationals and arithmetic registers

`reduced` transfers existential field bounds to the canonical rational.
`grid_registers` separates the cost of comparison from the fresh grid output.
The last lemmas also cover the odd-power series after dyadic range reduction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.UpdateBits
open Finset LogSeries GridArithmetic RunningTime.RAM

variable {b L d m D n i : ℕ} {x q : ℝ} {P : ℝ → Prop}

/-- Reducing after each instruction realizes the height bound. Both fields
need at most b+1 magnitude bits, plus a sign for the numerator. -/
theorem reduced (h : Fits b x) :
    ∃ r : ℚ, (r : ℝ) = x ∧ |r.num| ≤ 2 ^ b ∧ (r.den : ℤ) ≤ 2 ^ b := by
  obtain ⟨a, u, hu, ha, hd, rfl⟩ := h
  let r := Rat.divInt a u
  obtain ⟨c, hc, he⟩ := Rat.num_den_mk hu.ne' (rfl : r = Rat.divInt a u)
  have hp : 0 < c := by
    by_contra! hz
    exact (not_le_of_gt hu) (he.le.trans (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)))
  have h1 : 1 ≤ c := by omega
  refine ⟨r, Rat.cast_divInt _ _, ?_, ?_⟩
  · rw [hc, abs_mul, abs_of_pos hp] at ha
    exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans ha
  · exact (le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ r.den) h1).trans (he.ge.trans hd)

/-- Cross-products for exact comparisons, or for addition before reducing.
The unreduced numerator uses at most one additional carry bit. -/
theorem temporary {a u c v : ℤ} (ha : |a| ≤ 2 ^ b) (hu : |u| ≤ 2 ^ b)
    (hc : |c| ≤ 2 ^ b) (hv : |v| ≤ 2 ^ b) :
    |a*v| ≤ 2 ^ (b+b) ∧ |u*c| ≤ 2 ^ (b+b) ∧ |u*v| ≤ 2 ^ (b+b) ∧
    |a*v + u*c| ≤ 2 ^ (b+b+1) := by
  have mul {x y : ℤ} (hx : |x| ≤ 2 ^ b) (hy : |y| ≤ 2 ^ b) : |x*y| ≤ 2 ^ (b+b) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  refine ⟨mul ha hv, mul hu hc, mul hu hv, ?_⟩
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add (mul ha hv) (mul hu hc))

/-- Every grid comparison, cast and output, for a single coordinate. -/
def GridRegisters (m D : ℕ) (x : ℝ) (i : ℕ) (q : ℝ) (b : ℕ) :=
  Fits b (m : ℝ) ∧ Fits b (D : ℝ) ∧ Fits b (x * D) ∧ Fits b (x * D + m) ∧
  (∀ j : ℕ, j ≤ 2*m → Fits b j) ∧ Fits b ((i : ℝ) - m) ∧ Fits b q

theorem grid_registers (h : Fits b x) (hm : m ≤ L) (hd : D ≤ L)
    (hp : 0 < D) (hr : Rounded m D x i q) :
    GridRegisters m D x i q (b + 5*L + 1) ∧ OnDen L D q := by
  obtain ⟨hs, ht, hj, hi, hq⟩ := grid_fits h hp hr
  have hu : Nat.clog 2 (2*m) ≤ 2*L :=
    Nat.clog_le_of_le_pow ((show 2*m ≤ 2*L by omega).trans Nat.lt_two_pow_self.le)
  have hv : Nat.clog 2 D ≤ L := Nat.clog_le_of_le_pow (hd.trans Nat.lt_two_pow_self.le)
  exact ⟨⟨(natFits hm).mono (by omega), (natFits hd).mono (by omega),
    hs.mono (by omega), ht.mono (by omega), fun j h' ↦ (hj j h').mono (by omega),
    hi.mono (by omega), hq.mono (by omega)⟩, hr.2.1.symm ▸ grid_reset hm hd hp hr.1⟩

/-- A grid inventory or a transport entry is read afresh as a bounded integer
over the prescribed denominator. Nothing from the creating game's weights is used. -/
theorem inventory {A : Type} {T : ℕ} {w : ℕ → A → ℝ} (hp : 0 < D)
    (hd : D ≤ L) (hi : i ≤ L) : Input L T w ((i : ℝ) / D) := by
  have hL : (L : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
  apply Input.fixed
  exact ⟨i, D, by positivity, (abs_le.mpr (by constructor <;> omega)).trans hL,
    le_trans (by omega) hL, by simp⟩

/-- Signed powers of two for each prefix of a range reduction. -/
theorem rescale_level (h : Level L P d x) (hi : i ≤ L) :
    Level L P (d+4) (x * 2 ^ i) ∧ Level L P (d+4) (x / 2 ^ i) := by
  have ht : Level L P (d+3) ((2 : ℝ) ^ i) := StepVal.power (two_level L d P) hi
  exact ⟨h.up.up.up.mul ht, h.up.up.up.div ht (by positivity)⟩

/-- Odd-power sum for the range-reduced variant, also used at s = 2. -/
def oddLog (s : ℝ) (n : ℕ) :=
  2 * ∑ j ∈ range n, ((s-1)/(s+1)) ^ (2*j+1) / ((2*j+1 : ℕ) : ℝ)

/-- A term count up to n yields the same bound on every partial sum.
The cap L includes the largest odd exponent. -/
theorem oddLog_level (h : Level L P d x) (hp : 1 ≤ x) (hn : 2*n ≤ L) :
    Level L P (d+7) (oddLog x n) := by
  have h1 : Level L P (d+1) 1 := StepVal.one
  have ht := (h.up.sub h1).div (h.up.add h1) (by linarith)
  apply Level.mul (liftLevel (two_level L d P) (show d+2 ≤ d+6 by omega))
  apply StepVal.sum (range n) _ (by rw [card_range]; omega)
  intro j hj
  rw [mem_range] at hj
  have he : 2*j+1 ≤ L := by omega
  exact StepVal.div (StepVal.power ht he) (StepVal.nat he) (by positivity)

/-- Restore the integral multiple of the approximate log of two. -/
theorem restore_level (h : Level L P d x) (hp : 1 ≤ x) (hn : 2*n ≤ L) (hi : i ≤ L) :
    Level L P (d+11) (oddLog x n + i * oddLog 2 n) ∧
    Level L P (d+11) (oddLog x n - i * oddLog 2 n) := by
  have ht := two_level L d P
  have hg := oddLog_level ht (by norm_num) hn
  have hm : Level L P (d+10) ((i : ℝ) * oddLog 2 n) := StepVal.mul (StepVal.nat hi) hg
  have hs := (oddLog_level h.up.up hp hn).up
  exact ⟨hs.add hm, hs.sub hm⟩

private lemma bracket (hl : 1 ≤ x) (hu : x ≤ 2 ^ b) :
    ∃ i ≤ b, (2 : ℝ) ^ i ≤ x ∧ x ≤ 2 ^ (i+1) := by
  induction b with
  | zero => exact ⟨0, le_rfl, by simpa, by norm_num at hu ⊢; linarith⟩
  | succ b ih =>
    rcases le_total x (2 ^ b) with h | h
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩
    · exact ⟨b, by omega, h, hu⟩

/-- Field size alone bounds the number of doublings or halvings that
suffice for range reduction, even far outside a polynomial interval. -/
theorem reduction_count (h : Fits b x) (hp : 0 < x) :
    ∃ i ≤ b+1, (1 ≤ x * 2 ^ i ∧ x * 2 ^ i ≤ 2) ∨
      (1 ≤ x / 2 ^ i ∧ x / 2 ^ i ≤ 2) := by
  have upperBound (z : ℝ) (hz : Fits b z) : z ≤ 2 ^ b := by
    obtain ⟨a, u, hu, ha, _, rfl⟩ := hz
    rw [div_le_iff₀ (by positivity)]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (show (1 : ℝ) ≤ u by exact_mod_cast (show 1 ≤ u by omega)))
    exact_mod_cast (le_abs_self a).trans ha
  rcases le_total 1 x with hx | hx
  · obtain ⟨i, hi, hl, hu⟩ := bracket hx (upperBound _ h)
    refine ⟨i, by omega, Or.inr ?_⟩
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact ⟨hl, by rwa [pow_succ'] at hu⟩
  · obtain ⟨i, hi, hl, hu⟩ :=
      bracket ((le_div_iff₀ hp).mpr (by simpa)) (upperBound _ (h.inv hp))
    rw [le_div_iff₀ hp] at hl
    rw [div_le_iff₀ hp] at hu
    refine ⟨i+1, by omega, Or.inl ⟨by rwa [mul_comm], ?_⟩⟩
    rw [pow_succ]
    linarith

end OnlineMetricMatching.PathAllocation.UpdateBits
