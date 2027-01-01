module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleTransfer
public import OnlineMetricMatching.PathAllocation.Solver.Updates.LogSeries

/-!
# Numerical slopes at a mixed product point

`active_range` bounds every nonzero mass argument, including complementary
tails. `tail_estimate` and `offer_estimate` use the same exact branches as the
reward planes. Each nonconstant mass derivative uses two finite log sums.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Smooth

open Finset Real Updates Planes

variable {B J : Type} {I : B → Type} {U γ : ℝ}

/-- Upper bound for active log arguments and their reciprocals. -/
def radius (U γ : ℝ) := 2 * U / γ

/-- Magnitude bound for a mass derivative. -/
def massBound (U γ : ℝ) := 100 * U * (radius U γ + 1 + radius U γ) + 6

/-- Worst error for two logarithms in a single mass derivative. -/
def massError (U γ : ℝ) (n : ℕ) := 200 * U * (radius U γ / (n + 1))

/-- Replace only logarithms by finite sums, testing the exact tail. -/
def tailApprox (n : ℕ) (β p t : ℝ) :=
  if 0 < p ∧ p < 1 then
    t + 100 / β * (LogSeries.upper (1 - p) n - LogSeries.upper p n) +
      β * psi t * (1 - 2 * p)
  else 0

/-- The zero-flow branch performs no log computation. -/
def offerApprox (n : ℕ) (δ ω y t : ℝ) :=
  if 0 < y then
    100 / δ * (LogSeries.upper (2 * ω) n + 1 - LogSeries.upper y n) +
      (2 + t - δ * t ^ 2 / 2)
  else 0

theorem radius_large (hU : 2 ≤ U) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    2 * U ≤ radius U γ :=
  (le_div_iff₀ hγ).mpr (mul_le_of_le_one_right (by linarith) h1)

variable [Fintype B] [∀ b, Fintype (I b)] [∀ b, Nonempty (I b)]
  {v : Point I} {a : Atom I}

/-- The reference value is at least γ/U on an active face. -/
theorem mixed_lower {f : Form I} (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hv : IsPoint v) (hn : ∀ w, IsPoint w → 0 ≤ f.eval w) (hs : Separated U f)
    (ha : 0 < f.eval (mix γ v)) : γ / U ≤ f.eval (mix γ v) := by
  have h := f.uniform_pos hn (mix_valid hγ.le h1 hv) ha
  have hl := hs.resolve_left h.ne'
  rw [Form.eval_mix, div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left hl hγ.le).trans
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h1) (hn v hv)))

theorem active_range {f : Form I} (hU : 2 ≤ U) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hv : IsPoint v) (hn : ∀ w, IsPoint w → 0 ≤ f.eval w) (hs : Separated U f)
    (ha : 0 < f.eval (mix γ v)) (hu : f.eval (mix γ v) ≤ 2 * U) :
    1 / radius U γ ≤ f.eval (mix γ v) ∧ f.eval (mix γ v) ≤ radius U γ := by
  refine ⟨le_trans ?_ (mixed_lower hγ h1 hv hn hs ha), hu.trans (radius_large hU hγ h1)⟩
  have hp : 0 < U := by linarith
  unfold radius
  rw [div_div_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left hγ.le hp (by linarith)

section Scalar

variable {x y R : ℝ}

theorem reciprocal_le (hr : 0 < R) (hx : 1 / R ≤ x) : x⁻¹ ≤ R := by
  rw [one_div] at hx
  simpa using one_div_le_one_div_of_le (inv_pos.mpr hr) hx

theorem log_estimate (hr : 0 < R) (hx : 1 / R ≤ x ∧ x ≤ R) (n : ℕ) :
    |log x| ≤ R ∧ |log x - LogSeries.upper x n| ≤ R / (n + 1) := by
  obtain ⟨hl,hu,_,_,hw⟩ := LogSeries.bounds hr hx.1 hx.2 n
  refine ⟨log_bound ((one_div_pos.mpr hr).le.trans hx.1) (reciprocal_le hr hx.1) hx.2, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

theorem mul_bound {x y A C : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ C) : |x * y| ≤ A * C := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Both derivatives have one scaled difference of logs, with a possible unit offset. -/
private theorem two_logs {d k : ℝ} (hU : 2 ≤ U) (hγ : 0 < γ)
    (hd : 0 < d) (hi : d⁻¹ ≤ U) (hk : |k| ≤ 1)
    (hx : 1 / radius U γ ≤ x ∧ x ≤ radius U γ)
    (hy : 1 / radius U γ ≤ y ∧ y ≤ radius U γ) (n : ℕ) :
    |100 / d * (log x + k - log y)| ≤ 100 * U * (radius U γ + 1 + radius U γ) ∧
    |100 / d * (log x + k - log y) -
      100 / d * (LogSeries.upper x n + k - LogSeries.upper y n)| ≤ massError U γ n := by
  have hp : 0 < U := by linarith
  have hr : 0 < radius U γ := by unfold radius; positivity
  obtain ⟨xa,xe⟩ := log_estimate hr hx n
  obtain ⟨ya,ye⟩ := log_estimate hr hy n
  have hc : |100 / d| ≤ 100 * U := by
    rw [abs_of_pos (by positivity), div_eq_mul_inv]
    linarith
  constructor
  · exact mul_bound hc ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add xa hk)) ya))
  · rw [← mul_sub, show log x + k - log y -
        (LogSeries.upper x n + k - LogSeries.upper y n) =
        (log x - LogSeries.upper x n) - (log y - LogSeries.upper y n) by ring]
    exact (mul_bound hc ((abs_sub _ _).trans (add_le_add xe ye))).trans_eq
      (by unfold massError; ring)

variable {β p t δ ω : ℝ}

theorem tail_estimate (hU : 2 ≤ U) (hγ : 0 < γ) (hb : 0 < β) (hb' : β ≤ 1)
    (hi : β⁻¹ ≤ U) (hp : p ∈ Set.Icc 0 1) (ht : t ∈ priceRange)
    (hl : 0 < p → 1 / radius U γ ≤ p ∧ p ≤ radius U γ)
    (hu : p < 1 → 1 / radius U γ ≤ 1 - p ∧ 1 - p ≤ radius U γ) (n : ℕ) :
    |tailSlope β p t| ≤ massBound U γ ∧
    |tailSlope β p t - tailApprox n β p t| ≤ massError U γ n ∧
    |p + β * (1 - t / 2) * (p * (1 - p))| ≤ 4 * U := by
  have hpos : 0 < U := by linarith
  have hb0 := (abs_of_pos hb).trans_le hb'
  have ht0 : |t| ≤ 1 := abs_le.mpr ht
  have hp0 := (abs_of_nonneg hp.1).trans_le hp.2
  have hq : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have ht' : |1 - t / 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hprice := (abs_add_le p _).trans
    (add_le_add hp0 (mul_bound (mul_bound hb0 ht') (mul_bound hp0 hq)))
  have hprice' := hprice.trans (show (1 : ℝ) + 1 * 2 * (1 * 1) ≤ 4 * U by linarith)
  unfold tailSlope tailApprox
  split
  next h =>
    have ha : |psi t| ≤ 3 := by
      rw [abs_of_nonneg (psi_nonneg ht)]
      unfold psi
      nlinarith [ht.2]
    have hz : |1 - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
    have hw := mul_bound (mul_bound hb0 ha) hz
    obtain ⟨hsize,he⟩ := two_logs hU hγ hb hi (k := 0) (by norm_num) (hu h.2) (hl h.1) n
    simp only [add_zero] at hsize he
    refine ⟨?_, ?_, hprice'⟩
    · refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add ht0 hsize)) hw).trans ?_)
      unfold massBound
      linarith
    · rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
      exact he
  · refine ⟨?_, ?_, hprice'⟩ <;> simp only [sub_self, abs_zero] <;>
      simp only [massBound, massError, radius] <;> positivity

theorem offer_estimate (hU : 2 ≤ U) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hi : δ⁻¹ ≤ U)
    (hy : y ∈ Set.Icc 0 (2 * ω)) (ht : t ∈ priceRange) (hw : ω ≤ U)
    (hl : 0 < y → 1 / radius U γ ≤ y ∧ y ≤ radius U γ) (n : ℕ) :
    |offerSlope δ ω y t| ≤ massBound U γ ∧
    |offerSlope δ ω y t - offerApprox n δ ω y t| ≤ massError U γ n ∧
    |(1 - δ * t) * y| ≤ 4 * U := by
  have hpos : 0 < U := by linarith
  have hd0 := (abs_of_pos hd).trans_le hd'
  have ht0 : |t| ≤ 1 := abs_le.mpr ht
  have hz : |1 - δ * t| ≤ 2 := by
    linarith [abs_sub 1 (δ * t), abs_one (α := ℝ), mul_bound hd0 ht0]
  have hprice : |(1 - δ * t) * y| ≤ 4 * U := by
    refine (mul_bound hz ((abs_of_nonneg hy.1).trans_le hy.2)).trans ?_
    linarith
  unfold offerSlope offerApprox
  split
  next h =>
    have hr : 1 / radius U γ ≤ 2 * ω ∧ 2 * ω ≤ radius U γ :=
      ⟨(hl h).1.trans hy.2, (by linarith [radius_large hU hγ h1])⟩
    obtain ⟨hsize,he⟩ := two_logs hU hγ hd hi (k := 1) (by norm_num) hr (hl h) n
    refine ⟨?_, ?_, hprice⟩
    · have hg : |2 + t - δ * t ^ 2 / 2| ≤ 6 := by
        have hh := mul_bound hd0 (mul_bound ht0 ht0)
        rw [← sq] at hh
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, (abs_le.mp hh).1, (abs_le.mp hh).2]
      exact (abs_add_le _ _).trans (add_le_add hsize hg)
    · rw [add_sub_add_right_eq_sub]
      exact he
  · refine ⟨?_, ?_, hprice⟩ <;> simp only [sub_self, abs_zero] <;>
      simp only [massBound, massError, radius] <;> positivity

end Scalar
end OnlineMetricMatching.PathAllocation.Smooth
