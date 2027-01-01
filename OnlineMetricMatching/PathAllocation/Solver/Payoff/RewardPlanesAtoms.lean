module

public import OnlineMetricMatching.PathAllocation.Lift.Concavity
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.RewardPlanesAffine

/-!
# Supporting vectors for the reward and penalty terms

`Atom.slope` uses only the affine coefficients, arithmetic, signs and logarithms
of positive arguments at valid mixed points. `Atom.supporting` applies the two
joint reward planes on the appropriate faces. The price contribution remains
even when an endpoint makes the mass contribution unnecessary.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Planes

open Finset Real Updates

variable {B : Type} {I : B → Type}

/-- A single term of the payoff before its nonnegative multiplier. -/
inductive Atom (I : B → Type) where
  | affine (f : Form I)
  | negAbs (f : Form I)
  | negPos (f : Form I)
  | tail (β : ℝ) (p t : Form I)
  | offer (δ ω : ℝ) (y t : Form I)

/-- Slope of the negative absolute value, with the horizontal plane at equality. -/
def absSlope (p : ℝ) : ℝ := if p < 0 then 1 else if 0 < p then -1 else 0

/-- Slope of the negative positive part, including zero at equality. -/
def posSlope (p : ℝ) : ℝ := if 0 < p then -1 else 0

/-- A constant endpoint requires no log evaluations. -/
def tailSlope (β p t : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then
    t + 100 / β * (log (1 - p) - log p) + β * psi t * (1 - 2 * p)
  else 0

/-- Skip both logarithms on the zero-flow face. -/
def offerSlope (δ ω y t : ℝ) : ℝ :=
  if 0 < y then 100 / δ * (log (2 * ω) + 1 - log y) + (2 + t - δ * t ^ 2 / 2)
  else 0

private theorem abs_plane (x p : ℝ) : -|x| ≤ -|p| + absSlope p * (x - p) := by
  unfold absSlope
  split
  next h => rw [abs_of_neg h]; linarith [neg_le_abs x]
  next h =>
    split
    next h' => rw [abs_of_pos h']; linarith [le_abs_self x]
    next h' => simp [show p = 0 by linarith, abs_nonneg]

private theorem pos_plane (x p : ℝ) :
    -max x 0 ≤ -max p 0 + posSlope p * (x - p) := by
  unfold posSlope
  split
  next h => rw [max_eq_left h.le]; linarith [le_max_left x 0]
  next h => rw [max_eq_right (le_of_not_gt h)]; linarith [le_max_right x 0]

variable [Fintype B] [∀ b, Fintype (I b)]

/-- The only restrictions are the scalar parameters and the ranges of the two
reward arguments on the product. No independence of the forms is required. -/
def Atom.Valid : Atom I → Prop
  | .tail β p t => 0 < β ∧ β ≤ 1 ∧ ∀ w, IsPoint w →
      p.eval w ∈ Set.Icc 0 1 ∧ t.eval w ∈ priceRange
  | .offer δ ω y t => 0 < δ ∧ δ ≤ 1 ∧ ∀ w, IsPoint w →
      y.eval w ∈ Set.Icc 0 (2 * ω) ∧ t.eval w ∈ priceRange
  | _ => True

/-- Value before mixing. -/
def Atom.eval (a : Atom I) (w : Point I) : ℝ :=
  match a with
  | .affine f => f.eval w
  | .negAbs f => -|f.eval w|
  | .negPos f => -max (f.eval w) 0
  | .tail β p t => tailValue β (p.eval w, t.eval w)
  | .offer δ ω y t => offerReward δ ω (y.eval w, t.eval w)

/-- One coordinate of the vector at the supplied evaluation point.
When both arguments use the same variable, their contributions add. -/
def Atom.slope (a : Atom I) (w : Point I) : Point I :=
  match a with
  | .affine f => f.coeff
  | .negAbs f => fun b i ↦ absSlope (f.eval w) * f.coeff b i
  | .negPos f => fun b i ↦ posSlope (f.eval w) * f.coeff b i
  | .tail β p t => fun b i ↦
      tailSlope β (p.eval w) (t.eval w) * p.coeff b i +
      (p.eval w + β * (1 - t.eval w / 2) * (p.eval w * (1 - p.eval w))) * t.coeff b i
  | .offer δ ω y t => fun b i ↦
      offerSlope δ ω (y.eval w) (t.eval w) * y.coeff b i +
      (1 - δ * t.eval w) * y.eval w * t.coeff b i

theorem gain_scale (c : ℝ) (d u v : Point I) :
    gain (fun b i ↦ c * d b i) u v = c * gain d u v := by
  simp only [gain, mul_assoc, mul_sum]

private theorem gain_pair (A C : ℝ) (p t : Form I) (u v : Point I) :
    gain (fun b i ↦ A * p.coeff b i + C * t.coeff b i) u v =
      A * (p.eval u - p.eval v) + C * (t.eval u - t.eval v) := by
  simp only [Form.eval_sub, gain, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-- The comparison may be any product point, including an unsmoothed one.
The reference point is mixed so the face conditions are automatic. -/
theorem Atom.supporting [∀ b, Nonempty (I b)] {a : Atom I} (ha : a.Valid)
    {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) {v u : Point I} (hv : IsPoint v) (hu : IsPoint u) :
    a.eval u ≤ a.eval (mix γ v) + gain (a.slope (mix γ v)) u (mix γ v) := by
  have hm := mix_valid hγ.le h1 hv
  cases a with
  | affine f =>
    rw [eval, eval, slope, ← Form.eval_sub]
    exact le_of_eq (by ring)
  | negAbs f =>
    rw [eval, eval, slope, gain_scale, ← Form.eval_sub]
    exact abs_plane _ _
  | negPos f =>
    rw [eval, eval, slope, gain_scale, ← Form.eval_sub]
    exact pos_plane _ _
  | tail β p t =>
    rw [Valid] at ha
    obtain ⟨hb, hb', hr⟩ := ha
    obtain ⟨hp, ht⟩ := hr _ hm
    obtain ⟨hx, hs⟩ := hr _ hu
    have h₀ := p.face (fun w hw ↦ (hr w hw).1.1) hγ h1 hv hu
    have h₁ := p.upper_face (fun w hw ↦ (hr w hw).1.2) hγ h1 hv hu
    have h := tailValue_plane hb hb' hp ht hx hs h₀ h₁
    rw [eval, eval, slope, gain_pair, ← add_assoc]
    unfold tailSlope
    split
    · exact h
    next hf =>
      have he : p.eval u = p.eval (mix γ v) := by grind
      rw [he, sub_self, mul_zero] at h ⊢
      exact h
  | offer δ ω y t =>
    rw [Valid] at ha
    obtain ⟨hd, hd', hr⟩ := ha
    obtain ⟨hp, ht⟩ := hr _ hm
    obtain ⟨hx, hs⟩ := hr _ hu
    have h₀ := y.face (fun w hw ↦ (hr w hw).1.1) hγ h1 hv hu
    have h := offerReward_plane hd hd' hp ht hx hs h₀
    rw [eval, eval, slope, gain_pair, ← add_assoc]
    unfold offerSlope
    split
    · exact h
    next hf =>
      have he := (h₀.resolve_right hf).trans (le_antisymm (le_of_not_gt hf) hp.1).symm
      rw [he, sub_self, mul_zero] at h ⊢
      exact h

end OnlineMetricMatching.PathAllocation.Planes
