module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleSlopes

/-!
# Coordinate estimates for the finite-sum oracle

`gradient_estimate` bounds the exact vector and the effect of replacing the
logarithms by upper endpoints. The signs in the two penalty terms stay exact.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Smooth

open Finset Real Updates Planes

variable {B J : Type} {I : B → Type} {U γ : ℝ}

/-- Largest absolute coordinate before applying an atom's multiplier. -/
def atomBound (U γ : ℝ) := U + (massBound U γ * U + 4 * U * U)

/-- Coordinate bound for the full exact gradient. -/
def gradientBound (U γ : ℝ) := U ^ 2 * atomBound U γ

/-- Upper bound on the coordinate error before grid rounding. -/
def seriesError (U γ : ℝ) (n : ℕ) := U ^ 2 * (massError U γ n * U)

variable [Fintype B] [∀ b, Fintype (I b)] {v : Point I} {a : Atom I}

/-- Arithmetic evaluator for a single atom at a supplied point. -/
def approxSlope (n : ℕ) (a : Atom I) (w : Point I) : Point I :=
  match a with
  | .affine f => f.coeff
  | .negAbs f => fun b i ↦ absSlope (f.eval w) * f.coeff b i
  | .negPos f => fun b i ↦ posSlope (f.eval w) * f.coeff b i
  | .tail β p t => fun b i ↦
      tailApprox n β (p.eval w) (t.eval w) * p.coeff b i +
      (p.eval w + β * (1 - t.eval w / 2) * (p.eval w * (1 - p.eval w))) * t.coeff b i
  | .offer δ ω y t => fun b i ↦
      offerApprox n δ ω (y.eval w) (t.eval w) * y.coeff b i +
      (1 - δ * t.eval w) * y.eval w * t.coeff b i

private theorem combine {n : ℕ} {x z r p t : ℝ} (hU : 2 ≤ U)
    (h : |x| ≤ massBound U γ ∧ |x - z| ≤ massError U γ n ∧ |r| ≤ 4 * U)
    (hp : |p| ≤ U) (ht : |t| ≤ U) :
    |x * p + r * t| ≤ atomBound U γ ∧
    |x * p + r * t - (z * p + r * t)| ≤ massError U γ n * U := by
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add (mul_bound h.1 hp)
      (mul_bound h.2.2 ht)).trans ?_)
    exact le_add_of_nonneg_left (by linarith)
  · rw [add_sub_add_right_eq_sub, ← sub_mul]
    exact mul_bound h.2.1 hp

variable [∀ b, Nonempty (I b)]

/-- Atom bound valid even if the two affine arguments share the same coordinate. -/
theorem slope_estimate (hU : 2 ≤ U) (ha : a.Valid) (hc : Capped U a)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hv : IsPoint v) (n : ℕ) (b : B) (i : I b) :
    |a.slope (mix γ v) b i| ≤ atomBound U γ ∧
    |a.slope (mix γ v) b i - approxSlope n a (mix γ v) b i| ≤ massError U γ n * U := by
  have hp : 0 < U := by linarith
  have hm := mix_valid hγ.le h1 hv
  have trivialCase (x : ℝ) (hx : |x| ≤ U) :
      |x| ≤ atomBound U γ ∧ |x - x| ≤ massError U γ n * U := by
    rw [sub_self, abs_zero]
    refine ⟨hx.trans (le_add_of_nonneg_right ?_), ?_⟩
    · unfold massBound radius
      positivity
    · unfold massError radius
      positivity
  cases a with
  | affine f => exact trivialCase _ ((show Small U f from hc) b i)
  | negAbs f =>
    have hs : |absSlope (f.eval (mix γ v))| ≤ 1 := by
      unfold absSlope
      split_ifs <;> norm_num
    have hf : Small U f := hc
    exact trivialCase _ ((mul_bound hs (hf b i)).trans_eq (one_mul _))
  | negPos f =>
    have hs : |posSlope (f.eval (mix γ v))| ≤ 1 := by
      unfold posSlope
      split_ifs <;> norm_num
    have hf : Small U f := hc
    exact trivialCase _ ((mul_bound hs (hf b i)).trans_eq (one_mul _))
  | tail β p t =>
    obtain ⟨hb,hb',hr⟩ := ha
    obtain ⟨hi,hp',ht,hl,hu⟩ := hc
    obtain ⟨hx,hs⟩ := hr _ hm
    have lo := active_range hU hγ h1 hv (f := p) (fun w hw ↦ (hr w hw).1.1) hl
    have hn : ∀ w, IsPoint w → 0 ≤ p.compl.eval w := by
      intro w hw
      rw [Form.eval_compl]
      exact sub_nonneg.mpr (hr w hw).1.2
    have up := active_range hU hγ h1 hv hn hu
    simp only [Form.eval_compl] at up
    exact combine hU (tail_estimate hU hγ hb hb' hi hx hs
      (fun h ↦ lo h (by linarith [hx.2]))
      (fun h ↦ up (sub_pos.mpr h) (by linarith [hx.1])) n) (hp' b i) (ht b i)
  | offer δ ω y t =>
    obtain ⟨hd,hd',hr⟩ := ha
    obtain ⟨hi,hw,_,hy,ht,hl⟩ := hc
    obtain ⟨hx,hs⟩ := hr _ hm
    have lo := active_range hU hγ h1 hv (f := y) (fun w hw ↦ (hr w hw).1.1) hl
    exact combine hU (offer_estimate hU hγ h1 hd hd' hi hx hs hw
      (fun h ↦ lo h (by linarith [hx.2])) n) (hy b i) (ht b i)

variable [Fintype J] {c : J → ℝ} {atoms : J → Atom I}

/-- Input to the signed-grid instruction. -/
def approxGradient (c : J → ℝ) (atoms : J → Atom I) (γ : ℝ) (v : Point I)
    (n : ℕ) : Point I :=
  fun b i ↦ (1 - γ) * ∑ j, c j * approxSlope n (atoms j) (mix γ v) b i

theorem gradient_estimate (h : Data U c atoms) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hv : IsPoint v) (n : ℕ) (b : B) (i : I b) :
    |gradient c atoms γ v b i| ≤ gradientBound U γ ∧
    |gradient c atoms γ v b i - approxGradient c atoms γ v n b i| ≤ seriesError U γ n := by
  have hu : 0 < U := by linarith [h.large]
  have he (j : J) := slope_estimate h.large (h.valid j) (h.caps j) hγ h1 hv n b i
  have scale (x : ℝ) : |(1 - γ) * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  unfold gradient approxGradient
  rw [← mul_sub, ← sum_sub_distrib]
  simp only [← mul_sub]
  constructor
  · exact (scale _).trans (sum_bound h
      (by unfold atomBound massBound radius; positivity) (fun j ↦ (he j).1))
  · exact (scale _).trans (sum_bound h
      (by unfold massError radius; positivity) (fun j ↦ (he j).2))

end OnlineMetricMatching.PathAllocation.Smooth
