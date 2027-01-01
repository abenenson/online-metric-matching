module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.RewardPlanes
public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulusRewards
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Quantitative transfer to the uniform mixture

`transfer` combines a blockwise displacement estimate with the joint reward
moduli. The affine constants cancel. The same input bounds will also control
the logarithms in the gradient computation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Smooth

open Finset Real Updates Planes

variable {B J : Type} {I : B → Type} {U γ : ℝ}

/-- Bound on the nonconstant coefficients, including any repeated occurrences. -/
def Small (U : ℝ) (f : Form I) := ∀ b i, |f.coeff b i| ≤ U

/-- Positive masses at the uniform point have a known lower bound. -/
def Separated [Fintype B] [∀ b, Fintype (I b)] (U : ℝ) (f : Form I) :=
  f.eval (uniform I) = 0 ∨ 1 / U ≤ f.eval (uniform I)

/-- Numerical data for one term. Zero offer weights are allowed. -/
def Capped [Fintype B] [∀ b, Fintype (I b)] (U : ℝ) : Atom I → Prop
  | .affine f | .negAbs f | .negPos f => Small U f
  | .tail β p t => β⁻¹ ≤ U ∧ Small U p ∧ Small U t ∧ Separated U p ∧ Separated U p.compl
  | .offer δ ω y t => δ⁻¹ ≤ U ∧ ω ≤ U ∧ (0 < ω → ω⁻¹ ≤ U) ∧
      Small U y ∧ Small U t ∧ Separated U y

/-- A common cap on the data of a finite sum. -/
structure Data [Fintype B] [∀ b, Fintype (I b)] [Fintype J]
    (U : ℝ) (c : J → ℝ) (a : J → Atom I) : Prop where
  large : 2 ≤ U
  blocks : Fintype.card B ≤ U
  count : Fintype.card J ≤ U
  weights : ∀ j, 0 ≤ c j ∧ c j ≤ U
  valid : ∀ j, (a j).Valid
  caps : ∀ j, Capped U (a j)

/-- Per-atom factor after bounding the two argument displacements. -/
def factor (U : ℝ) :=
  1 + (4 + 400 * U + 3) + (ChargeModulus.flowFactor (2 * U) U (2 * U) + 4 * U)

/-- Coefficient of the square-root mixing error. -/
def modulus (U : ℝ) := U ^ 2 * (2 * U ^ 2) * factor U

theorem log_bound {x R : ℝ} (hx : 0 ≤ x) (hi : x⁻¹ ≤ R) (hu : x ≤ R) :
    |log x| ≤ R :=
  abs_le.mpr ⟨(neg_le_neg hi).trans (neg_inv_le_log hx), (log_le_self hx).trans hu⟩

theorem weight_log {ω : ℝ} (hU : 2 ≤ U) (hw : 0 ≤ ω) (hw' : ω ≤ U)
    (hi : 0 < ω → ω⁻¹ ≤ U) : |log (2 * ω)| ≤ 2 * U := by
  refine log_bound (by positivity) ?_ (by linarith)
  rcases hw.eq_or_lt with e | e
  · simp [← e]; linarith
  rw [← one_div]
  refine (one_div_le_one_div_of_le e (show ω ≤ 2 * ω by linarith)).trans ?_
  rw [one_div]
  linarith [hi e]

variable [Fintype B] [∀ b, Fintype (I b)] [∀ b, Nonempty (I b)]
  {v : Point I} {a : Atom I}

omit [∀ b, Nonempty (I b)] in
private theorem displacement {u : Point I} {f : Form I} (hU : 2 ≤ U)
    (hb : Fintype.card B ≤ U) (hf : Small U f) (hv : IsPoint v) (hu : IsPoint u) :
    f.eval u - f.eval v ≤ 2 * U ^ 2 := by
  have h := gain_le_of_close (d := f.coeff) (g := fun _ _ ↦ 0) hu hv
    (δ := U) (fun b i ↦ by simpa using hf b i)
  rw [← Form.eval_sub] at h
  have hz : gain (fun _ _ ↦ 0) u v = 0 := by simp [gain]
  rw [hz] at h
  nlinarith

private theorem movement {f : Form I} (hU : 2 ≤ U)
    (hb : Fintype.card B ≤ U) (hf : Small U f) (hv : IsPoint v) (hγ : 0 < γ) :
    |f.eval v - f.eval (mix γ v)| ≤ 2 * U ^ 2 * γ := by
  rw [Form.eval_mix, show f.eval v - ((1 - γ) * f.eval v + γ * f.eval (uniform I)) =
    (f.eval v - f.eval (uniform I)) * γ by ring, abs_mul, abs_of_pos hγ]
  apply mul_le_mul_of_nonneg_right _ hγ.le
  exact abs_le.mpr ⟨by linarith [displacement hU hb hf hv uniform_valid],
    displacement hU hb hf uniform_valid hv⟩

theorem atom_transfer (hU : 2 ≤ U) (hb : Fintype.card B ≤ U) (ha : a.Valid)
    (hc : Capped U a) (hv : IsPoint v) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    |a.eval v - a.eval (mix γ v)| ≤ factor U * (2 * U ^ 2 * √γ) := by
  have hp : 0 < U := by linarith
  have hm := mix_valid hγ.le h1 hv
  have hl := le_sqrt_of_sq_le (show γ ^ 2 ≤ γ by nlinarith)
  have hs : √(2 * U ^ 2 * γ) ≤ 2 * U ^ 2 * √γ := by
    rw [sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (.inr (by nlinarith))) (by positivity)
  have hd (f : Form I) (hf : Small U f) :
      |f.eval v - f.eval (mix γ v)| ≤ 2 * U ^ 2 * √γ :=
    (movement hU hb hf hv hγ).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hF : 0 ≤ ChargeModulus.flowFactor (2 * U) U (2 * U) := by
    unfold ChargeModulus.flowFactor
    positivity
  have hbase : 2 * U ^ 2 * √γ ≤ factor U * (2 * U ^ 2 * √γ) :=
    le_mul_of_one_le_left (by positivity) (by unfold factor; linarith)
  cases a with
  | affine f => exact (hd f hc).trans hbase
  | negAbs f =>
    rw [Atom.eval, Atom.eval, neg_sub_neg, abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((hd f hc).trans hbase)
  | negPos f =>
    rw [Atom.eval, Atom.eval, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans ((hd f hc).trans hbase)
  | tail β p t =>
    obtain ⟨hβ,hβ',hr⟩ := ha
    obtain ⟨hi,hp',ht,_⟩ := hc
    obtain ⟨hx,hs'⟩ := hr _ hv
    obtain ⟨hy,ht'⟩ := hr _ hm
    refine (ChargeModulus.tail hβ hβ' hi hx hy hs' ht' (movement hU hb hp' hv hγ)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left (hd t ht) (by norm_num))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold factor; linarith) (by positivity)
  | offer δ ω y t =>
    obtain ⟨hδ,hδ',hr⟩ := ha
    obtain ⟨hi,hw,hwi,hy',ht,_⟩ := hc
    obtain ⟨hx,hs'⟩ := hr _ hv
    obtain ⟨hy,ht'⟩ := hr _ hm
    have hw0 : 0 ≤ ω := by linarith [hx.1,hx.2]
    refine (ChargeModulus.offer hδ hδ' hi (U := 2 * U) (by linarith) (by linarith)
      (weight_log hU hw0 hw hwi) hx hy hs' ht' (movement hU hb hy' hv hγ)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hs hF)
      (mul_le_mul_of_nonneg_left (hd t ht) (by positivity))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold factor; linarith) (by positivity)

variable [Fintype J] {c : J → ℝ} {atoms : J → Atom I}

omit [∀ b, Nonempty (I b)] in
/-- Bound any sum with the same multipliers. -/
theorem sum_bound {f : J → ℝ} {A : ℝ} (h : Data U c atoms)
    (hA : 0 ≤ A) (hf : ∀ j, |f j| ≤ A) : |∑ j, c j * f j| ≤ U ^ 2 * A := by
  have hp : 0 < U := by linarith [h.large]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, U * A := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (h.weights j).1]
      exact mul_le_mul (h.weights j).2 (hf j) (abs_nonneg _) hp.le
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right h.count (by positivity)

/-- Quantitative smoothing for the whole finite sum. -/
theorem transfer (h : Data U c atoms) (hv : IsPoint v) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    |value c atoms v - value c atoms (mix γ v)| ≤ modulus U * √γ := by
  have hp : 0 < U := by linarith [h.large]
  simp only [value, ← sum_sub_distrib, ← mul_sub]
  refine (sum_bound h (by unfold factor ChargeModulus.flowFactor; positivity)
    (fun j ↦ atom_transfer h.large h.blocks (h.valid j) (h.caps j) hv hγ h1)).trans_eq ?_
  unfold modulus
  ring

end OnlineMetricMatching.PathAllocation.Smooth
