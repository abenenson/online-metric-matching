module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesGrid

/-!
# Finding a mixed service by probability updates

`Oracle.weights` iterates from unit weights, using just a pure reply and a rounded
supergradient at the normalized point. The iterator is generic in the scalar type.

`averaged_service` bounds the exact affine payoff at every product point for the
empirical distribution of all replies. `grid_service` converts this into a bound on
a target dominated by the maximum payoff, after rounding to integer ticks.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.Updates

open Finset

variable {B S R : Type} {I : B → Type}

/-- The oracle may break ties differently at different iterations. -/
structure Oracle (I : B → Type) (S R : Type) where
  reply : ℕ → ((b : B) → I b → R) → S
  grad : ℕ → ((b : B) → I b → R) → S → (b : B) → I b → R

section Iterator

variable [∀ b, Fintype (I b)] [AddCommMonoid R] [One R] [Mul R] [Div R]

/-- The raw weights at time `j`, before taking reply `j`. -/
def Oracle.weights (o : Oracle I S R) (η : R) : ℕ → (b : B) → I b → R
  | 0 => fun _ _ ↦ 1
  | j + 1 =>
    let w := o.weights η j
    let v := fun b i ↦ w b i / ∑ k, w b k
    let g := o.grad j v (o.reply j v)
    fun b i ↦ w b i * (1 + η * g b i)

/-- The empirical distribution of a nonempty prefix of pure replies. -/
def average [DecidableEq S] (T : ℕ) (a : ℕ → S) [NatCast R] (s : S) : R :=
  (∑ j ∈ range T, if a j = s then (1 : R) else 0) / T

end Iterator

noncomputable section

section Average

variable [Fintype S] [DecidableEq S] {T : ℕ}

/-- Every round contributes one unit before scaling. -/
theorem average_prob (hT : 0 < T) (a : ℕ → S) : IsProb (average T a) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · unfold average
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ ↦ by split <;> norm_num
  · unfold average
    rw [← sum_div, sum_comm]
    simp [hT.ne']

omit [Fintype S] in
theorem average_first_pos (hT : 0 < T) (a : ℕ → S) : 0 < average T a (a 0) (R := ℝ) := by
  apply div_pos _ (by positivity)
  refine sum_pos' (fun _ _ ↦ by split <;> norm_num) ⟨0, mem_range.mpr hT, ?_⟩
  simp

/-- Affinity converts the payoff of the empirical distribution into a time average. -/
theorem payoff_average {X : Type} (offset : X → ℝ) (slope : X → S → ℝ)
    (hT : 0 < T) (a : ℕ → S) (u : X) :
    payoff offset slope (average T a) u =
      (∑ j ∈ range T, (offset u + slope u (a j))) / T := by
  unfold payoff average
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div]
  simp [ite_mul, hT.ne']

end Average

variable [Fintype B] [∀ b, Fintype (I b)]

/-- Rounding loses at most twice the coordinate error per block. -/
theorem gain_le_of_close {g d u v : Point I} {δ : ℝ} (hu : IsPoint u) (hv : IsPoint v)
    (hd : ∀ b i, |d b i - g b i| ≤ δ) :
    gain d u v ≤ gain g u v + Fintype.card B * (2 * δ) := by
  have block (b : B) :
      ∑ i, (d b i * (u b i - v b i) - g b i * (u b i - v b i)) ≤ 2 * δ := by
    calc
      _ ≤ ∑ i, (δ * u b i + δ * v b i) := by
        refine sum_le_sum fun i _ ↦ ?_
        obtain ⟨hl, hr⟩ := abs_le.mp (hd b i)
        linarith only [mul_le_mul_of_nonneg_right hr ((hu b).1 i),
          mul_le_mul_of_nonneg_right hl ((hv b).1 i)]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hu b).2, (hv b).2]; ring
  have h := sum_le_sum (s := univ) fun b _ ↦ block b
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  exact sub_le_iff_le_add'.mp h

/-- The exact payoff has a service-independent term and one price per live site.
Only the pure payoffs are needed for the smoothed game. -/
structure Game (I : B → Type) (S : Type) where
  offset : Point I → ℝ
  slope : Point I → S → ℝ
  smooth : S → Point I → ℝ
  old : ℝ
  τ : ℝ
  η : ℝ
  G : ℝ

/-- Local oracle and parameter conditions. The supporting vector is for the smoothed
game. Neither the chosen action nor its gradient needs to optimize the exact game. -/
structure Valid (P : Game I S) (o : Oracle I S ℝ) (T : ℕ) : Prop where
  tolerance : 0 ≤ P.τ
  rate : 0 < P.η
  small : P.η * P.G ≤ 1 / 2
  quadratic : Fintype.card B * P.η * P.G ^ 2 ≤ P.τ
  rounds : 0 < T
  enough : (∑ b, (Fintype.card (I b) : ℝ)) ≤ P.η * T * P.τ
  witness : ∀ v, IsPoint v → ∃ s, P.smooth s v ≤ P.old + 2 * P.τ
  best : ∀ j v, IsPoint v → ∀ s, P.smooth (o.reply j v) v ≤ P.smooth s v
  transfer : ∀ s u, IsPoint u → P.offset u + P.slope u s ≤ P.smooth s u + P.τ
  bounded : ∀ j v, IsPoint v → ∀ b i, |o.grad j v (o.reply j v) b i| ≤ P.G
  support : ∀ j v, IsPoint v → ∃ d : Point I,
    (∀ u, IsPoint u → P.smooth (o.reply j v) u ≤ P.smooth (o.reply j v) v + gain d u v) ∧
    ∀ b i, |d b i - o.grad j v (o.reply j v) b i| ≤ P.τ / (4 * Fintype.card B)

variable {P : Game I S} {o : Oracle I S ℝ} {T : ℕ}

/-- Normalized product point seen by the oracle. -/
def Oracle.point (o : Oracle I S ℝ) (η : ℝ) (j : ℕ) : Point I :=
  fun b ↦ normalize (o.weights η j b)

/-- Actual pure service chosen at time `j`. -/
def Oracle.action (o : Oracle I S ℝ) (η : ℝ) (j : ℕ) : S :=
  o.reply j (o.point η j)

/-- Actual rounded vector used in the update. -/
def Oracle.gradient (o : Oracle I S ℝ) (η : ℝ) (j : ℕ) : Point I :=
  o.grad j (o.point η j) (o.action η j)

omit [Fintype B] in
theorem Oracle.step (o : Oracle I S ℝ) (η : ℝ) (j : ℕ) (b : B) (i : I b) :
    o.weights η (j+1) b i = o.weights η j b i * (1 + η * o.gradient η j b i) := rfl

variable [∀ b, Nonempty (I b)]

theorem Valid.weights_pos (h : Valid P o T) (j : ℕ) :
    ∀ b i, 0 < o.weights P.η j b i := by
  induction j with
  | zero => exact fun _ _ ↦ one_pos
  | succ j ih =>
    have hv : IsPoint (o.point P.η j) := fun b ↦ normalize_prob (ih b)
    intro b i
    rw [Oracle.step]
    apply mul_pos (ih b i)
    have hg : |o.gradient P.η j b i| ≤ P.G := h.bounded j _ hv b i
    linarith only [h.small, mul_le_mul_of_nonneg_left (abs_le.mp hg).1 h.rate.le]

theorem Valid.point_valid (h : Valid P o T) (j : ℕ) : IsPoint (o.point P.η j) :=
  fun b ↦ normalize_prob (h.weights_pos j b)

/-- At a fixed comparator the local losses are the best-response allowance,
the transfer allowance, and half a tolerance from rounding the gradient. -/
theorem Valid.round_bound (h : Valid P o T) (j : ℕ) {u : Point I} (hu : IsPoint u) :
    P.offset u + P.slope u (o.action P.η j) ≤ P.old + 7 / 2 * P.τ +
      gain (o.gradient P.η j) u (o.point P.η j) := by
  have hv := h.point_valid j
  obtain ⟨s, hs⟩ := h.witness _ hv
  have hb : P.smooth (o.action P.η j) (o.point P.η j) ≤ P.old + 2 * P.τ :=
    (h.best j _ hv s).trans hs
  obtain ⟨d, hd, hc⟩ := h.support j _ hv
  have hgain : gain d u (o.point P.η j) ≤ gain (o.gradient P.η j) u (o.point P.η j) +
      Fintype.card B * (2 * (P.τ / (4 * Fintype.card B))) := gain_le_of_close hu hv hc
  have he : (Fintype.card B : ℝ) * (2 * (P.τ / (4 * Fintype.card B))) ≤ P.τ / 2 := by
    by_cases hz : Fintype.card B = 0
    · rw [hz, Nat.cast_zero, zero_mul]
      exact div_nonneg h.tolerance (by norm_num)
    · have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hz
      apply le_of_eq
      field_simp
      ring
  have hsupp : P.smooth (o.action P.η j) u ≤ P.smooth (o.action P.η j) (o.point P.η j) +
      gain d u (o.point P.η j) := hd _ hu
  linarith only [hb, hsupp, hgain, he, h.transfer (o.action P.η j) u hu]

variable [Fintype S] [DecidableEq S]

/-- The same empirical distribution works simultaneously against every exact
product point. No optimization over distributions of product points is needed. -/
theorem averaged_service (h : Valid P o T) :
    IsProb (average T (o.action P.η)) ∧
    ∀ u, IsPoint u → payoff P.offset P.slope (average T (o.action P.η)) u ≤
      P.old + 6 * P.τ := by
  refine ⟨average_prob h.rounds _, fun u hu ↦ ?_⟩
  have hr : ∑ j ∈ range T, gain (o.gradient P.η j) u (o.point P.η j) ≤ T * (2 * P.τ) :=
    regret_le (w := o.weights P.η) (g := o.gradient P.η) h.rate h.small
      (fun j ↦ h.bounded j _ (h.point_valid j)) (fun _ _ ↦ rfl) (o.step P.η)
      h.enough h.quadratic hu
  have hall := sum_le_sum (s := range T) fun j _ ↦ h.round_bound j hu
  rw [sum_add_distrib (f := fun _ ↦ P.old + 7 / 2 * P.τ), sum_const, card_range,
    nsmul_eq_mul] at hall
  rw [payoff_average _ _ h.rounds, div_le_iff₀ (by exact_mod_cast h.rounds)]
  linarith only [hall, hr, mul_nonneg (Nat.cast_nonneg T) h.tolerance]

/-- Round the average, keeping the leftover mass at the first reply. -/
def Oracle.serviceTicks (o : Oracle I S ℝ) (η : ℝ) (T M : ℕ) : S → ℕ :=
  ticks M (average T (o.action η)) (o.action η 0)

/-- The target represents half the service cost plus the new potential. Its
domination assumption is the lower comparison with the maximum exact payoff.
The output includes integer mass, support, distance, and the priced guarantee. -/
theorem grid_service (h : Valid P o T) {M : ℕ} (hM : 0 < M)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ u, IsPoint u → ∀ s, |P.slope u s| ≤ L)
    (target : (S → ℝ) → ℝ)
    (dom : ∀ p, IsProb p → ∃ u, IsPoint u ∧ target p ≤ payoff P.offset P.slope p u) :
    let p := average T (o.action P.η) (R := ℝ)
    let n := o.serviceTicks P.η T M
    (∑ s, n s = M) ∧ IsProb (onGrid M n) ∧ (∀ s, p s = 0 → n s = 0) ∧
      (∑ s, |onGrid M n s - p s| ≤ 2 * Fintype.card S / (M : ℝ)) ∧
      target (onGrid M n) ≤ P.old + 6 * P.τ + L * (2 * Fintype.card S / (M : ℝ)) := by
  obtain ⟨hp, hb⟩ := averaged_service h
  have hn := ticks_sum hp M (o.action P.η 0)
  have hq := onGrid_prob hM hn
  have hd := ticks_error hp hM (o.action P.η 0)
  refine ⟨hn, hq, fun _ hz ↦ ticks_support (average_first_pos h.rounds _) M hz, hd, ?_⟩
  obtain ⟨u, hu, hdom⟩ := dom _ hq
  exact hdom.trans ((payoff_le_of_dist hL (hs u hu) hd).trans
    (add_le_add (hb u hu) le_rfl))

end
end OnlineMetricMatching.PathAllocation.Updates
