module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.RewardPlanesAtoms
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdates

/-!
# A supporting vector for a mixed sum of rewards and penalties

`supporting` lifts each joint plane through the uniform mixture and adds the
contributions to every coordinate. `rounded_support` supplies the supporting
vector required by `Updates.Valid.support` from a payoff expansion and coordinate
error bounds. `rounded_bound` also gives the resulting inequality directly.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Planes

open Finset Updates

variable {B J : Type} {I : B → Type} [Fintype B] [∀ b, Fintype (I b)] [Fintype J]

/-- The sum before mixing. Repeated summands and shared coordinates are allowed. -/
def value (c : J → ℝ) (a : J → Atom I) (w : Point I) : ℝ :=
  ∑ j, c j * (a j).eval w

/-- Supergradient in the original coordinates, with the inner scale applied once. -/
def gradient (c : J → ℝ) (a : J → Atom I) (γ : ℝ) (v : Point I) : Point I :=
  fun b i ↦ (1 - γ) * ∑ j, c j * (a j).slope (mix γ v) b i

private theorem gain_mix (d u v : Point I) (γ : ℝ) :
    gain d (mix γ u) (mix γ v) = (1 - γ) * gain d u v := by
  unfold gain mix
  simp only [mul_sum]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

private theorem gain_sum (d : J → Point I) (u v : Point I) :
    gain (fun b i ↦ ∑ j, d j b i) u v = ∑ j, gain (d j) u v := by
  simp only [gain, sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_comm

theorem gradient_gain (c : J → ℝ) (a : J → Atom I) (γ : ℝ) (u v : Point I) :
    gain (gradient c a γ v) u v =
      ∑ j, c j * gain ((a j).slope (mix γ v)) (mix γ u) (mix γ v) := by
  unfold gradient
  rw [gain_scale, ← gain_mix, gain_sum (fun j b i ↦ c j * (a j).slope (mix γ v) b i)]
  exact sum_congr rfl fun j _ ↦ gain_scale _ _ _ _

variable [∀ b, Nonempty (I b)] {c : J → ℝ} {a : J → Atom I} {γ : ℝ} {u v : Point I}

/-- An exact supporting plane for the whole smoothed payoff. -/
theorem supporting (hc : ∀ j, 0 ≤ c j) (ha : ∀ j, (a j).Valid)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hv : IsPoint v) (hu : IsPoint u) :
    value c a (mix γ u) ≤ value c a (mix γ v) + gain (gradient c a γ v) u v := by
  rw [gradient_gain, value, value, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Atom.supporting (ha j) hγ h1 hv (mix_valid hγ.le h1 hu)) (hc j)

/-- Coordinate errors of at most ε cost at most 2ε per simplex block. -/
theorem rounded_bound (hc : ∀ j, 0 ≤ c j) (ha : ∀ j, (a j).Valid)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hv : IsPoint v) (hu : IsPoint u)
    {g : Point I} {ε : ℝ} (he : ∀ b i, |gradient c a γ v b i - g b i| ≤ ε) :
    value c a (mix γ u) ≤ value c a (mix γ v) + gain g u v + Fintype.card B * (2 * ε) := by
  rw [add_assoc]
  exact (supporting hc ha hγ h1 hv hu).trans (add_le_add le_rfl (gain_le_of_close hu hv he))

/-- Instantiate the support field for a chosen reply. Only this reply's payoff
expansion on valid product points and rounded coordinate errors are needed. -/
theorem rounded_support {S : Type} (P : Game I S) (o : Oracle I S ℝ) (j : ℕ)
    (hv : IsPoint v) (hc : ∀ k, 0 ≤ c k) (ha : ∀ k, (a k).Valid)
    (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hexp : ∀ u, IsPoint u → P.smooth (o.reply j v) u = value c a (mix γ u))
    (he : ∀ b i, |gradient c a γ v b i - o.grad j v (o.reply j v) b i| ≤
      P.τ / (4 * Fintype.card B)) :
    ∃ d : Point I,
      (∀ u, IsPoint u → P.smooth (o.reply j v) u ≤ P.smooth (o.reply j v) v + gain d u v) ∧
      ∀ b i, |d b i - o.grad j v (o.reply j v) b i| ≤ P.τ / (4 * Fintype.card B) := by
  refine ⟨gradient c a γ v, fun u hu ↦ ?_, he⟩
  rw [hexp u hu, hexp v hv]
  exact supporting hc ha hγ h1 hv hu

end OnlineMetricMatching.PathAllocation.Planes
