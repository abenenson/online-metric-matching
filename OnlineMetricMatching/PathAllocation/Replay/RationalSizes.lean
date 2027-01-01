module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LogSeriesBits

/-!
# Bit charges for rational arithmetic

`Fits.reduced` transfers representation bounds to the canonical rational. The
Euclidean algorithm `gcdCount` returns both the divisor and the number of long
divisions. Its second component costs at most two divisions per magnitude bit.
`RationalOp.raw_spec` and `RationalOp.raw_width` describe the intermediate
fields. `rationalCost_le` gives a uniform cubic charge for one instruction,
and `sum_rationalCost_le` sums the charges over a finite index set.
-/

@[expose] public section

namespace OnlineMetricMatching.PathAllocation

variable {L : ℕ} {p q : ℚ}

/-- Inclusive field bounds for the reduced fraction. Positivity is built into `ℚ`. -/
def RatHeight (L : ℕ) (p : ℚ) : Prop :=
  |p.num| ≤ 2 ^ L ∧ p.den ≤ 2 ^ L

theorem RatHeight.num (hp : RatHeight L p) : p.num.natAbs ≤ 2 ^ L := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact_mod_cast hp.1

/-- Euclid on magnitudes, counting one long division per nonterminal call. -/
def gcdCount (a b : ℕ) : ℕ × ℕ :=
  if h : a = 0 then (b, 0)
  else
    let r := gcdCount (b % a) a
    (r.1, r.2 + 1)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The counted algorithm returns the usual gcd. -/
theorem gcdCount_fst (a b : ℕ) : (gcdCount a b).1 = Nat.gcd a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [gcdCount]
    split
    · subst a
      simp
    · rename_i ha
      exact (ih _ (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) a).trans (Nat.gcd_rec a b).symm

/-- Once the next divisor is nonzero, the following remainder is at most half
the current divisor. -/
theorem euclid_half {a r : ℕ} (hr : 0 < r) (hra : r ≤ a) : 2 * (a % r) ≤ a := by
  have h₁ := Nat.mod_lt a hr
  have h₂ : a % r ≤ a - r := by
    rw [Nat.mod_eq_sub_mod hra]
    exact Nat.mod_le _ _
  omega

/-- Only the first argument (the divisor) needs a size bound. -/
theorem gcdCount_snd_le {a : ℕ} (ha : a < 2 ^ L) (b : ℕ) :
    (gcdCount a b).2 ≤ 2 * L := by
  induction L generalizing a b with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    simp [gcdCount]
  | succ L ih =>
    by_cases az : a = 0
    · simp [az, gcdCount]
    rw [gcdCount, dite_eq_right az]
    by_cases hz : b % a = 0
    · simp only [hz, gcdCount, ↓reduceDIte]
      omega
    have hr := euclid_half (Nat.pos_of_ne_zero hz) (Nat.mod_lt b (Nat.pos_of_ne_zero az)).le
    rw [pow_succ] at ha
    have hs := ih (a := a % (b % a)) (by omega) (b % a)
    rw [gcdCount, dite_eq_right hz]
    change (gcdCount (a % (b % a)) (b % a)).2 + 1 + 1 ≤ _
    omega

/-- The two exact divisions by the counted gcd recover the canonical fields.
A negative denominator transfers its sign to the numerator. -/
theorem reduced_fields (n d : ℤ) (hd : d ≠ 0) :
    let g := (gcdCount d.natAbs n.natAbs).1
    0 < g ∧ (g : ℤ) ∣ d.sign * n ∧ g ∣ d.natAbs ∧
      (Rat.divInt n d).num = d.sign * n / g ∧ (Rat.divInt n d).den = d.natAbs / g := by
  dsimp only
  rw [gcdCount_fst, Rat.num_divInt, Rat.den_divInt, ite_eq_right hd]
  exact ⟨Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hd),
    dvd_mul_of_dvd_right (Int.gcd_dvd_right d n) _, Nat.gcd_dvd_left _ _, rfl, rfl⟩

/-- Reduction does not increase either field's magnitude. -/
theorem RatHeight.divInt {n d : ℤ} (hd : d ≠ 0) (hn : n.natAbs ≤ 2 ^ L)
    (hu : d.natAbs ≤ 2 ^ L) : RatHeight L (Rat.divInt n d) := by
  obtain ⟨_, _, _, hnum, hden⟩ := reduced_fields n d hd
  constructor
  · rw [hnum, ← Int.natCast_natAbs]
    have h := Int.natAbs_ediv_le_natAbs (d.sign * n) ((gcdCount d.natAbs n.natAbs).1 : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hd, one_mul] at h
    exact_mod_cast h.trans hn
  · rw [hden]
    exact (Nat.div_le_self _ _).trans hu

/-- Every bounded real representation gives a reduced rational of the same height. -/
theorem Fits.reduced {x : ℝ} (h : Fits L x) :
    ∃ p : ℚ, (p : ℝ) = x ∧ |p.num| ≤ 2 ^ L ∧ p.den ≤ 2 ^ L := by
  obtain ⟨a, d, hd, ha, hu, rfl⟩ := h
  refine ⟨Rat.divInt a d, Rat.cast_divInt a d, RatHeight.divInt hd.ne' ?_ ?_⟩
  · rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact_mod_cast ha
  · rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_of_pos hd]
    exact_mod_cast hu

/-- A real height certificate suffices even when the rational is already fixed. -/
theorem RatHeight.of_fits (h : Fits L (p : ℝ)) : RatHeight L p := by
  obtain ⟨q, he, hq⟩ := h.reduced
  exact (Rat.cast_injective he : q = p) ▸ (show RatHeight L q from hq)

/-- The arithmetic and comparison cases of a rational instruction. -/
inductive RationalOp where
  | add | sub | mul | div | le
  deriving DecidableEq

namespace RationalOp

/-- Before reduction, the two fields are a numerator and a signed denominator.
Comparison instead returns the two sides of a signed integer comparison. -/
def raw (op : RationalOp) (p q : ℚ) : ℤ × ℤ :=
  match op with
  | .add => (p.num * q.den + q.num * p.den, (p.den : ℤ) * q.den)
  | .sub => (p.num * q.den - q.num * p.den, (p.den : ℤ) * q.den)
  | .mul => (p.num * q.num, (p.den : ℤ) * q.den)
  | .div => (p.num * q.den, (p.den : ℤ) * q.num)
  | .le => (p.num * q.den, q.num * p.den)

/-- The unreduced arithmetic fields have the indicated value, and the two
comparison products decide the original order. -/
theorem raw_spec (op : RationalOp) (p q : ℚ) (hd : op = .div → q ≠ 0) :
    let r := op.raw p q
    let represents := fun z : ℚ ↦ r.2 ≠ 0 ∧ Rat.divInt r.1 r.2 = z
    match op with
    | .add => represents (p + q)
    | .sub => represents (p - q)
    | .mul => represents (p * q)
    | .div => represents (p / q)
    | .le => (r.1 ≤ r.2 ↔ p ≤ q) := by
  have h : (p.den : ℤ) ≠ 0 := by exact_mod_cast p.den_nz
  have k : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  cases op with
  | add =>
    refine ⟨mul_ne_zero h k, ?_⟩
    simp only [raw, Rat.add_def', ← Int.natCast_mul, Rat.divInt_ofNat]
  | sub =>
    refine ⟨mul_ne_zero h k, ?_⟩
    simp only [raw, Rat.sub_def', ← Int.natCast_mul, Rat.divInt_ofNat]
  | mul =>
    refine ⟨mul_ne_zero h k, ?_⟩
    simp only [raw, Rat.mul_def', ← Int.natCast_mul, Rat.divInt_ofNat]
  | div => exact ⟨mul_ne_zero h (Rat.num_ne_zero.mpr (hd rfl)), (Rat.div_def' p q).symm⟩
  | le => exact (Rat.le_iff p q).symm

/-- Each product has magnitude at most `2^(2*L)`, including both sides of
comparison and the signed denominator in division. -/
theorem products (hp : RatHeight L p) (hq : RatHeight L q) :
    (p.num * (q.den : ℤ)).natAbs ≤ 2 ^ (2 * L) ∧
    (q.num * (p.den : ℤ)).natAbs ≤ 2 ^ (2 * L) ∧
    (p.num * q.num).natAbs ≤ 2 ^ (2 * L) ∧
    ((p.den : ℤ) * q.den).natAbs ≤ 2 ^ (2 * L) ∧
    ((p.den : ℤ) * q.num).natAbs ≤ 2 ^ (2 * L) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, two_mul, pow_add]
  exact ⟨Nat.mul_le_mul hp.num hq.2, Nat.mul_le_mul hq.num hp.2,
    Nat.mul_le_mul hp.num hq.num, Nat.mul_le_mul hp.2 hq.2, Nat.mul_le_mul hp.2 hq.num⟩

/-- Strict magnitude bound with room for the carry even at the inclusive endpoints. -/
theorem raw_width (op : RationalOp) (hp : RatHeight L p) (hq : RatHeight L q) :
    (op.raw p q).1.natAbs < 2 ^ (2 * L + 2) ∧
    (op.raw p q).2.natAbs < 2 ^ (2 * L + 2) := by
  obtain ⟨a, b, c, d, e⟩ := products hp hq
  have plus := Int.natAbs_add_le (p.num * q.den) (q.num * p.den)
  have minus := Int.natAbs_sub_le (p.num * q.den) (q.num * p.den)
  have pos : 0 < (2 : ℕ) ^ (2 * L) := by positivity
  rw [pow_add]
  cases op <;> simp only [raw] <;> omega

end RationalOp

/-- Comparison stops after cross multiplication. Arithmetic runs Euclid
on the magnitudes of the signed pair, denominator first. -/
def RationalOp.divisions (op : RationalOp) (p q : ℚ) : ℕ :=
  if op = .le then 0
  else
    let r := op.raw p q
    (gcdCount r.2.natAbs r.1.natAbs).2

theorem RationalOp.divisions_le (op : RationalOp) (hp : RatHeight L p) (hq : RatHeight L q) :
    op.divisions p q ≤ 2 * (2 * L + 2) := by
  unfold divisions
  split
  · exact Nat.zero_le _
  · exact gcdCount_snd_le (op.raw_width hp hq).2 _

/-- Fixed-width schoolbook tariff. At width `w` charge `16*w²` for a product
or long division (including remainder), and `8*w` for a linear pass. Reserve
four products and two exact divisions, plus one division per Euclidean step.
The 16 fixed passes cover input and output copies, sign handling, addition or
subtraction, comparison and final tests. Four more per step pay for the zero
test and register moves. Unused reservations are charged even on comparison.
This is a bit cost convention, independent of the implementation of Lean integers. -/
def schoolbookCost (w steps : ℕ) : ℕ :=
  (6 + steps) * (16 * w ^ 2) + (16 + 4 * steps) * (8 * w)

/-- One signed bit in addition to the magnitude width in `RationalOp.raw_width`. -/
def rationalCost (L : ℕ) (op : RationalOp) (p q : ℚ) : ℕ :=
  schoolbookCost (2 * L + 3) (op.divisions p q)

/-- Cubic per-instruction charge at a common input height. The bound covers
the cost even when a divisor is zero, without assigning semantics to that case. -/
theorem rationalCost_le (op : RationalOp) (hp : RatHeight L p) (hq : RatHeight L q) :
    rationalCost L op p q ≤ 4096 * (L + 1) ^ 3 := by
  calc
    _ ≤ schoolbookCost (2 * L + 3) (2 * (2 * L + 2)) := by
      unfold rationalCost schoolbookCost
      have := op.divisions_le hp hq
      gcongr
    _ ≤ _ := by
      unfold schoolbookCost
      ring_nf
      gcongr <;> norm_num

/-- Sum the charge over any finite collection of instructions with a common bound. -/
theorem sum_rationalCost_le {ι : Type*} (s : Finset ι) (op : ι → RationalOp)
    (p q : ι → ℚ) (hp : ∀ i ∈ s, RatHeight L (p i)) (hq : ∀ i ∈ s, RatHeight L (q i)) :
    ∑ i ∈ s, rationalCost L (op i) (p i) (q i) ≤ s.card * (4096 * (L + 1) ^ 3) := by
  simpa using Finset.sum_le_sum (s := s)
    (fun i hi ↦ rationalCost_le (op i) (hp i hi) (hq i hi))

end OnlineMetricMatching.PathAllocation
