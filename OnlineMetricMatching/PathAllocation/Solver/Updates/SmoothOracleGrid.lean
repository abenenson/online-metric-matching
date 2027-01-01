module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleGradient
public import OnlineMetricMatching.PathAllocation.Solver.Updates.GridRounding

/-!
# Precision choices and signed grid rounding

`input_bound` supplies the hypothesis of `GridArithmetic.gridCmd_bounded`.
`rounded_estimate` applies to any implementation returning its specified result.
`roundUp_spec` gives one explicit implementation by a natural ceiling.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Smooth

open Finset Real Updates Planes

variable {B J : Type} {I : B → Type} {U γ : ℝ}

/-- Minimum denominator. Any larger integer, including a dyadic choice, works. -/
def denominator (U : ℝ) : ℕ := ⌈8 * U ^ 2⌉₊

/-- Sufficient number of terms for error at most one grid unit before rounding. -/
def terms (U γ : ℝ) (D : ℕ) : ℕ := ⌈D * (200 * U ^ 4 * radius U γ)⌉₊

/-- Integral magnitude bound for both the grid input and its rounded output. -/
def limit (U γ : ℝ) : ℕ := ⌈gradientBound U γ + 1⌉₊

/-- Numerical requirements for the mixed oracle. -/
structure Precision (U γ : ℝ) (D n : ℕ) : Prop where
  large : 2 ≤ U
  positive : 0 < γ
  unit : γ ≤ 1
  grid : denominator U ≤ D
  series : terms U γ D ≤ n

variable {D n : ℕ} {τ x q : ℝ}

theorem sufficient (hU : 2 ≤ U) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    Precision U γ (denominator U) (terms U γ (denominator U)) :=
  ⟨hU, hγ, h1, le_rfl, le_rfl⟩

theorem Precision.grid_le (h : Precision U γ D n) : 8 * U ^ 2 ≤ (D : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr h.grid)

theorem Precision.grid_pos (h : Precision U γ D n) : 0 < D := by
  have hu : 0 < U := by linarith [h.large]
  exact_mod_cast (show (0 : ℝ) < D from lt_of_lt_of_le (by positivity) h.grid_le)

theorem Precision.series_le (h : Precision U γ D n) : seriesError U γ n ≤ 1 / (D : ℝ) := by
  have hd := h.grid_pos
  have hn : D * (200 * U ^ 4 * radius U γ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h.series)
  unfold seriesError massError
  field_simp
  linarith only [hn]

/-- Two grid units fit inside the solver's coordinate allowance. -/
theorem Precision.budget (h : Precision U γ D n) (ht : 1 / U ≤ τ)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ U) : 1 / (D : ℝ) + 1 / (D : ℝ) ≤ τ / (4 * b) := by
  have hd := h.grid_pos
  have hu : 0 < U := by linarith [h.large]
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity))
  field_simp
  nlinarith [h.grid_le]

/-- Index in the signed grid of radius L and denominator D. -/
def index (L D : ℕ) (x : ℝ) : ℕ := ⌈x * D + ((L * D : ℕ) : ℝ)⌉₊

/-- Concrete tie convention matching the grid command. -/
def roundUp (L D : ℕ) (x : ℝ) : ℝ :=
  GridArithmetic.point (L * D) D (index L D x)

theorem roundUp_spec {L : ℕ} (hd : 0 < D) (hx : |x| ≤ L) :
    GridArithmetic.Rounded (L * D) D x (index L D x) (roundUp L D x) := by
  let m := L * D
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have h0 : 0 ≤ x * D + (m : ℝ) := by
    unfold m
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hd'.le]
  have h2 : index L D x ≤ 2 * m := by
    unfold index
    apply Nat.ceil_le.mpr
    unfold m
    push_cast
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hd'.le]
  exact GridArithmetic.rounded_of_index hd h2 (Nat.le_ceil _) (Nat.ceil_lt_add_one h0)

variable [Fintype B] [∀ b, Fintype (I b)] [∀ b, Nonempty (I b)]
  {v : Point I} {a : Atom I}
variable [Fintype J] {c : J → ℝ} {atoms : J → Atom I}

/-- Precondition for bounded grid search, with offset `limit U γ * D`. -/
theorem input_bound (h : Data U c atoms) (hp : Precision U γ D n) (hv : IsPoint v)
    (b : B) (i : I b) : |approxGradient c atoms γ v n b i| ≤ limit U γ := by
  obtain ⟨hs,he⟩ := gradient_estimate h hp.positive hp.unit hv n b i
  have hd := hp.grid_pos
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hm := hp.series_le.trans ((one_div_le_one_div_of_le one_pos h1).trans_eq (one_div_one))
  refine le_trans ?_ (Nat.le_ceil (gradientBound U γ + 1))
  rw [abs_sub_comm] at he
  exact (abs_le.mpr (by constructor <;>
    linarith [(abs_le.mp hs).1, (abs_le.mp hs).2, (abs_le.mp he).1, (abs_le.mp he).2]))

/-- Bound and precision for any output satisfying the signed grid specification. -/
theorem rounded_estimate (h : Data U c atoms) (hp : Precision U γ D n) (ht : 1 / U ≤ τ)
    (hv : IsPoint v) (b : B) (i : I b) {k : ℕ}
    (hr : GridArithmetic.Rounded (limit U γ * D) D (approxGradient c atoms γ v n b i) k q) :
    |q| ≤ limit U γ ∧ |gradient c atoms γ v b i - q| ≤ τ / (4 * Fintype.card B) := by
  have hd := hp.grid_pos
  obtain ⟨_,_,hl,hu,hq,hq'⟩ := hr
  have hb : (0 : ℝ) < Fintype.card B := by
    let _ : Nonempty B := ⟨b⟩
    positivity
  constructor
  · have hz : (D : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, neg_div, mul_div_cancel_right₀ _ hz] at hl
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hz] at hu
    exact abs_le.mpr ⟨hl,hu⟩
  · have he := (gradient_estimate h hp.positive hp.unit hv n b i).2.trans hp.series_le
    refine (abs_sub_le _ (approxGradient c atoms γ v n b i) _).trans
      ((add_le_add he ?_).trans (hp.budget ht hb h.blocks))
    rw [abs_of_nonpos (sub_nonpos.mpr hq)]
    linarith

end OnlineMetricMatching.PathAllocation.Smooth
