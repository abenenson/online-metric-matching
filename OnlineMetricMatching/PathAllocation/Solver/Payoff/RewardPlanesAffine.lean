module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret

/-!
# Affine arguments on a product of finite simplexes

For a nonnegative affine form, `Form.uniform_lower` bounds its value at the
blockwise uniform point by comparison with any other point. Thus after mixing,
a zero can occur only for a form that vanishes everywhere. Applying this to
the complement gives the other endpoint of a probability interval.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Planes

open Finset Updates

variable {B : Type} {I : B → Type}

/-- An affine form on the entire array. Coefficients may have either sign. -/
structure Form (I : B → Type) where
  const : ℝ
  coeff : Point I

/-- Complement of a probability argument. -/
def Form.compl (f : Form I) : Form I := ⟨1 - f.const, fun b i ↦ -f.coeff b i⟩

variable [∀ b, Fintype (I b)] {γ : ℝ} {u v : Point I}

/-- Uniform within each block, regardless of its size. -/
def uniform (I : B → Type) [∀ b, Fintype (I b)] : Point I :=
  fun b _ ↦ 1 / (Fintype.card (I b) : ℝ)

/-- The argument used for all smoothed evaluations. -/
def mix (γ : ℝ) (u : Point I) : Point I :=
  fun b i ↦ (1 - γ) * u b i + γ * uniform I b i

theorem uniform_valid [∀ b, Nonempty (I b)] : IsPoint (uniform I) := by
  intro b
  refine ⟨fun i ↦ by unfold uniform; positivity, ?_⟩
  unfold uniform
  rw [← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (by positivity)]

theorem mix_valid [∀ b, Nonempty (I b)] (hγ : 0 ≤ γ) (h1 : γ ≤ 1) (hu : IsPoint u) :
    IsPoint (mix γ u) := by
  intro b
  have h := uniform_valid (I := I) b
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr h1) ((hu b).1 i))
    (mul_nonneg hγ (h.1 i)), ?_⟩
  unfold mix
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hu b).2, h.2]
  ring

variable [Fintype B]

/-- Evaluation with one summand per coordinate. -/
def Form.eval (f : Form I) (u : Point I) : ℝ :=
  f.const + ∑ b, ∑ i, f.coeff b i * u b i

@[simp] theorem Form.eval_compl (f : Form I) (u : Point I) :
    f.compl.eval u = 1 - f.eval u := by
  simp only [eval, compl, neg_mul, sum_neg_distrib]
  ring

theorem Form.eval_sub (f : Form I) (u v : Point I) :
    f.eval u - f.eval v = gain f.coeff u v := by
  simp [eval, gain, mul_sub, sum_sub_distrib]

theorem Form.eval_mix (f : Form I) (γ : ℝ) (u : Point I) :
    f.eval (mix γ u) = (1 - γ) * f.eval u + γ * f.eval (uniform I) := by
  unfold eval mix
  simp only [mul_add, mul_left_comm (f.coeff _ _) (1 - γ),
    mul_left_comm (f.coeff _ _) γ, sum_add_distrib, ← mul_sum]
  ring

/-- Pulling the linear part back through mixing multiplies it by `1 - γ`. -/
theorem Form.mix_sub (f : Form I) (γ : ℝ) (u v : Point I) :
    f.eval (mix γ u) - f.eval (mix γ v) = (1 - γ) * gain f.coeff u v := by
  rw [eval_mix, eval_mix, ← eval_sub]
  ring

/-- Largest block size, with value one for the empty product. -/
def width (I : B → Type) [∀ b, Fintype (I b)] : ℕ :=
  max 1 (univ.sup fun b ↦ Fintype.card (I b))

theorem width_one : 1 ≤ width I := le_max_left _ _

variable [∀ b, Nonempty (I b)]

/-- The uniform point contains at least a `1 / width` fraction of any product point.
The residual is normalized separately in every block. -/
private theorem residual (hu : IsPoint u) :
    ∃ r : Point I, IsPoint r ∧ ∀ b i,
      (width I : ℝ) * uniform I b i = u b i + (width I - 1 : ℝ) * r b i := by
  have hD : (1 : ℝ) ≤ width I := by exact_mod_cast width_one (I := I)
  have hw := uniform_valid (I := I)
  have hle (b : B) (i : I b) : u b i ≤ (width I : ℝ) * uniform I b i := by
    have h := single_le_sum (f := u b) (fun j _ ↦ (hu b).1 j) (mem_univ i)
    rw [(hu b).2] at h
    refine h.trans ?_
    have hc : Fintype.card (I b) ≤ width I :=
      (le_sup (f := fun b ↦ Fintype.card (I b)) (mem_univ b)).trans (le_max_right _ _)
    rw [uniform, ← mul_div_assoc, mul_one, one_le_div (by positivity)]
    exact_mod_cast hc
  rcases hD.eq_or_lt with e | e
  · refine ⟨uniform I, hw, fun b i ↦ ?_⟩
    have hl (k : I b) (_ : k ∈ univ) : u b k ≤ uniform I b k := by
      simpa [← e] using hle b k
    have he := (sum_eq_sum_iff_of_le hl).mp ((hu b).2.trans (hw b).2.symm) i (mem_univ i)
    rw [← e, he]
    ring
  have hd := sub_pos.mpr e
  let r : Point I := fun b i ↦ (width I * uniform I b i - u b i) / (width I - 1 : ℝ)
  refine ⟨r, fun b ↦ ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (hle b i)) hd.le, ?_⟩, ?_⟩
  · unfold r
    rw [← sum_div, sum_sub_distrib, ← mul_sum, (hw b).2, (hu b).2, mul_one, div_self hd.ne']
  · intro b i
    unfold r
    rw [mul_div_cancel₀ _ hd.ne']
    ring

/-- Quantitative lower bound using any witness, even on the boundary. -/
theorem Form.uniform_lower (f : Form I) (hn : ∀ w, IsPoint w → 0 ≤ f.eval w)
    (hu : IsPoint u) : f.eval u / width I ≤ f.eval (uniform I) := by
  obtain ⟨r, hr, he⟩ := residual hu
  have hD : (1 : ℝ) ≤ width I := by exact_mod_cast width_one (I := I)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < width I), mul_comm]
  have eq : width I * f.eval (uniform I) = f.eval u + (width I - 1 : ℝ) * f.eval r := by
    have h (b : B) (i : I b) :
        width I * (f.coeff b i * uniform I b i) =
          f.coeff b i * u b i + (width I - 1 : ℝ) * (f.coeff b i * r b i) := by
      rw [mul_left_comm, he]
      ring
    unfold eval
    simp only [mul_add, mul_sum, h, sum_add_distrib]
    ring
  rw [eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hD) (hn r hr))

theorem Form.uniform_pos (f : Form I) (hn : ∀ w, IsPoint w → 0 ≤ f.eval w)
    (hu : IsPoint u) (hp : 0 < f.eval u) : 0 < f.eval (uniform I) :=
  (div_pos hp (by exact_mod_cast width_one (I := I) : (0 : ℝ) < width I)).trans_le
    (f.uniform_lower hn hu)

/-- A zero at the mixed point forces every comparison to have zero mass. -/
theorem Form.face (f : Form I) (hn : ∀ w, IsPoint w → 0 ≤ f.eval w)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hv : IsPoint v) (hu : IsPoint u) :
    f.eval u = 0 ∨ 0 < f.eval (mix γ v) := by
  rcases (hn u hu).eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  rw [eval_mix]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) (hn v hv))
    (mul_pos hγ (f.uniform_pos hn hu h))

/-- The corresponding condition for a tail of mass one. -/
theorem Form.upper_face (f : Form I) (hn : ∀ w, IsPoint w → f.eval w ≤ 1)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hv : IsPoint v) (hu : IsPoint u) :
    f.eval u = 1 ∨ f.eval (mix γ v) < 1 := by
  have h := f.compl.face (fun w hw ↦ by rw [eval_compl]; exact sub_nonneg.mpr (hn w hw))
    hγ h1 hv hu
  rw [eval_compl, eval_compl, sub_eq_zero, sub_pos] at h
  exact h.imp_left Eq.symm

end OnlineMetricMatching.PathAllocation.Planes
