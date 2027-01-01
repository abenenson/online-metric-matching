module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rounding finite distributions

`grid_error` lets the implementation distribute leftover ticks in any way
above the coordinate floors. `ticks` puts them all at one supported site.
`payoff_le_of_dist` prices the resulting change for an affine payoff.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Updates

open Finset

variable {S : Type} [Fintype S] {p : S → ℝ} {M : ℕ}

/-- The mass represented by integer counts on a grid of size `M`. -/
def onGrid (M : ℕ) (n : S → ℕ) (s : S) : ℝ := n s / (M : ℝ)

/-- Integer ticks before assigning the leftover mass. -/
def floors (M : ℕ) (p : S → ℝ) (s : S) : ℕ := ⌊(M : ℝ) * p s⌋₊

theorem floors_le (hp : IsProb p) (M : ℕ) : ∑ s, floors M p s ≤ M := by
  have h : ∑ s, (floors M p s : ℝ) ≤ ∑ s, M * p s := by
    apply sum_le_sum
    intro s _
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp.1 s))
  rw [← mul_sum, hp.2, mul_one] at h
  exact_mod_cast h

theorem onGrid_prob (hM : 0 < M) {n : S → ℕ} (hn : ∑ s, n s = M) :
    IsProb (onGrid M n) := by
  refine ⟨fun s ↦ by unfold onGrid; positivity, ?_⟩
  unfold onGrid
  rw [← sum_div, ← Nat.cast_sum, hn, div_self (by positivity)]

/-- Only shortfalls need to be bounded coordinatewise. The signed errors cancel. -/
theorem grid_error (hp : IsProb p) (hM : 0 < M) {n : S → ℕ} (hn : ∑ s, n s = M)
    (hfloor : ∀ s, floors M p s ≤ n s) :
    ∑ s, |onGrid M n s - p s| ≤ 2 * Fintype.card S / (M : ℝ) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have h (s : S) : p s - onGrid M n s ≤ 1 / (M : ℝ) := by
    have h1 : (floors M p s : ℝ) ≤ n s := by exact_mod_cast hfloor s
    have h2 : (M : ℝ) * p s < (floors M p s : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold onGrid
    field_simp
    linarith
  calc
    _ ≤ ∑ s, (onGrid M n s - p s + 2 * (1 / (M : ℝ))) := by
      refine sum_le_sum fun s _ ↦ abs_le.mpr ⟨?_, ?_⟩
      · linarith [h s]
      · exact le_add_of_nonneg_right (by positivity)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, (onGrid_prob hM hn).2, hp.2,
        sum_const, card_univ, nsmul_eq_mul]
      ring

variable [DecidableEq S]

/-- Floor and assign all remaining ticks to `s₀`. -/
def ticks (M : ℕ) (p : S → ℝ) (s₀ s : S) : ℕ :=
  floors M p s + if s = s₀ then M - ∑ t, floors M p t else 0

theorem ticks_sum (hp : IsProb p) (M : ℕ) (s₀ : S) : ∑ s, ticks M p s₀ s = M := by
  simp [ticks, sum_add_distrib, Nat.add_sub_of_le (floors_le hp M)]

theorem ticks_support {s₀ : S} (hs : 0 < p s₀) (M : ℕ) {s : S} (hz : p s = 0) :
    ticks M p s₀ s = 0 := by
  have hne : s ≠ s₀ := fun h ↦ hs.ne' (h ▸ hz)
  simp [ticks, hne, floors, hz]

theorem ticks_error (hp : IsProb p) (hM : 0 < M) (s₀ : S) :
    ∑ s, |onGrid M (ticks M p s₀) s - p s| ≤ 2 * Fintype.card S / (M : ℝ) :=
  grid_error hp hM (ticks_sum hp M s₀) fun _ ↦ Nat.le_add_right _ _

section Payoff

variable {X : Type}

/-- The constant part and the service prices may depend arbitrarily on the other player. -/
def payoff (offset : X → ℝ) (slope : X → S → ℝ) (p : S → ℝ) (u : X) : ℝ :=
  offset u + ∑ s, p s * slope u s

omit [DecidableEq S] in
/-- A uniform bound on price slopes converts mass error to payoff error. -/
theorem payoff_le_of_dist {offset : X → ℝ} {slope : X → S → ℝ} {u : X}
    {q : S → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hs : ∀ s, |slope u s| ≤ L)
    (hd : ∑ s, |q s - p s| ≤ ε) :
    payoff offset slope q u ≤ payoff offset slope p u + L * ε := by
  have h : ∑ s, (q s * slope u s - p s * slope u s) ≤ ∑ s, L * |q s - p s| := by
    apply sum_le_sum
    intro s _
    rw [← sub_mul, mul_comm L]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs s) (abs_nonneg _)
  rw [sum_sub_distrib, ← mul_sum] at h
  unfold payoff
  linarith only [h, mul_le_mul_of_nonneg_left hd hL]

end Payoff
end OnlineMetricMatching.PathAllocation.Updates
