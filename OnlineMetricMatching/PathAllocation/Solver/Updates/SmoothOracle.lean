module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleGrid

/-!
# A quantitative smooth oracle for probability updates

`valid_of_rounded` verifies the probability-update interface for any implementation
of the signed-grid specification. `oracle_valid` uses the explicit finite log
sums and upward rounding. The application supplies a payoff expansion, a pure
minimizer, the pointwise game bound and the numerical step choices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Smooth

open Finset Real Updates Planes

variable {B J : Type} {I : B → Type} {U γ : ℝ}

variable {S : Type} [Fintype B] [∀ b, Fintype (I b)] [Fintype J]
  {P : Game I S} {c : S → J → ℝ} {a : S → J → Atom I} {D n T : ℕ}

/-- A sufficient upper threshold for mixing. Its reciprocal is polynomial in U. -/
def mixLimit (U : ℝ) := (1 / (U * (1 + modulus U))) ^ 2

theorem mixLimit_range (hU : 2 ≤ U) : 0 < mixLimit U ∧ mixLimit U ≤ 1 := by
  have hp : 0 < U := by linarith
  have hm : 0 ≤ modulus U := by
    unfold modulus factor ChargeModulus.flowFactor
    positivity
  have h : 1 ≤ U * (1 + modulus U) := by nlinarith
  have hl := one_div_le_one_div_of_le one_pos h
  rw [one_div_one] at hl
  unfold mixLimit
  exact ⟨by positivity, pow_le_one₀ (by positivity) hl⟩

/-- Any smaller positive dyadic mix also buys the required accuracy. -/
theorem mix_budget {τ : ℝ} (hU : 2 ≤ U) (ht : 1 / U ≤ τ) (h : γ ≤ mixLimit U) :
    modulus U * √γ ≤ τ := by
  have hp : 0 < U := by linarith
  have hm : 0 ≤ modulus U := by
    unfold modulus factor ChargeModulus.flowFactor
    positivity
  have hl := sqrt_le_sqrt h
  rw [mixLimit, sqrt_sq (by positivity)] at hl
  refine (mul_le_mul_of_nonneg_left hl hm).trans (le_trans ?_ ht)
  field_simp
  linarith

/-- Explicit polynomial upper bounds on the integer thresholds. -/
theorem thresholds (hU : 2 ≤ U) (hγ : 0 < γ) (D : ℕ) :
    (denominator U : ℝ) < 8 * U ^ 2 + 1 ∧
    (terms U γ D : ℝ) < D * (200 * U ^ 4 * radius U γ) + 1 ∧
    (limit U γ : ℝ) < gradientBound U γ + 2 := by
  have hp : 0 < U := by linarith
  have hr : 0 < radius U γ := by unfold radius; positivity
  have hb : 0 ≤ gradientBound U γ := by unfold gradientBound atomBound massBound; positivity
  refine ⟨Nat.ceil_lt_add_one (by positivity), Nat.ceil_lt_add_one (by positivity), ?_⟩
  unfold limit
  linarith [Nat.ceil_lt_add_one (show 0 ≤ gradientBound U γ + 1 by positivity)]

/-- The same atom expansion evaluates exact and mixed payoffs. -/
structure Expansion (P : Game I S) (U γ : ℝ) (c : S → J → ℝ) (a : S → J → Atom I) : Prop where
  data : ∀ s, Data U (c s) (a s)
  exactPay : ∀ s u, IsPoint u → P.offset u + P.slope u s = value (c s) (a s) u
  smooth : ∀ s u, IsPoint u → P.smooth s u = value (c s) (a s) (mix γ u)

/-- Numerical inequalities for the parameters chosen by the caller. -/
structure Settings (P : Game I S) (U γ : ℝ) (D n T : ℕ) : Prop where
  precision : Precision U γ D n
  tolerance : 1 / U ≤ P.τ
  mixError : modulus U * √γ ≤ P.τ
  magnitude : limit U γ ≤ P.G
  rate : 0 < P.η
  small : P.η * P.G ≤ 1 / 2
  quadratic : Fintype.card B * P.η * P.G ^ 2 ≤ P.τ
  rounds : 0 < T
  enough : (∑ b, (Fintype.card (I b) : ℝ)) ≤ P.η * T * P.τ

/-- The chosen reply minimizes the service-dependent part at the mixed point. -/
def Minimizes (P : Game I S) (γ : ℝ) (reply : ℕ → Point I → S) : Prop :=
  ∀ j v, IsPoint v → ∀ s, P.slope (mix γ v) (reply j v) ≤ P.slope (mix γ v) s

/-- An oracle with arbitrary tie breaking and an explicit arithmetic gradient. -/
def oracle (U γ : ℝ) (D n : ℕ) (c : S → J → ℝ) (a : S → J → Atom I)
    (reply : ℕ → Point I → S) : Oracle I S ℝ where
  reply := reply
  grad _ v s b i := roundUp (limit U γ) D (approxGradient (c s) (a s) γ v n b i)

variable [∀ b, Nonempty (I b)]

/-- Apply the numerical estimates at just the chosen reply in each iteration.
The pointwise witness is the pure-service upper bound of the exact game. -/
theorem valid_of_rounded (h : Expansion P U γ c a) (hs : Settings P U γ D n T)
    (witness : ∀ u, IsPoint u → ∃ s, P.offset u + P.slope u s ≤ P.old + 2 * P.τ)
    (o : Oracle I S ℝ) (best : Minimizes P γ o.reply)
    (hr : ∀ j v, IsPoint v → ∀ b i, ∃ k,
      GridArithmetic.Rounded (limit U γ * D) D
        (approxGradient (c (o.reply j v)) (a (o.reply j v)) γ v n b i) k
        (o.grad j v (o.reply j v) b i)) : Updates.Valid P o T := by
  have hp := hs.precision
  have hu : 0 < U := by linarith [hp.large]
  have hm (v : Point I) (hv : IsPoint v) := mix_valid hp.positive.le hp.unit hv
  have eq (s : S) (v : Point I) (hv : IsPoint v) :
      P.smooth s v = P.offset (mix γ v) + P.slope (mix γ v) s :=
    (h.smooth s v hv).trans (h.exactPay s _ (hm v hv)).symm
  have est (j : ℕ) (v : Point I) (hv : IsPoint v) (b : B) (i : I b) :
      |o.grad j v (o.reply j v) b i| ≤ limit U γ ∧
      |gradient (c (o.reply j v)) (a (o.reply j v)) γ v b i - o.grad j v (o.reply j v) b i| ≤
        P.τ / (4 * Fintype.card B) := by
    obtain ⟨k,hk⟩ := hr j v hv b i
    exact rounded_estimate (h.data _) hp hs.tolerance hv b i hk
  refine ⟨(one_div_pos.mpr hu).le.trans hs.tolerance, hs.rate, hs.small, hs.quadratic,
    hs.rounds, hs.enough, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨s,hb⟩ := witness _ (hm v hv)
    exact ⟨s, (eq s v hv).trans_le hb⟩
  · intro j v hv s
    rw [eq _ v hv, eq _ v hv]
    exact add_le_add le_rfl (best j v hv s)
  · intro s u hu'
    rw [h.exactPay s u hu', h.smooth s u hu']
    have hb := (transfer (h.data s) hu' hp.positive hp.unit).trans hs.mixError
    exact sub_le_iff_le_add'.mp (abs_le.mp hb).2
  · exact fun j v hv b i ↦ (est j v hv b i).1.trans hs.magnitude
  · intro j v hv
    have hd := h.data (o.reply j v)
    exact rounded_support P o j hv (fun k ↦ (hd.weights k).1) hd.valid
      hp.positive hp.unit (h.smooth _) (fun b i ↦ (est j v hv b i).2)

/-- All fields of the update theorem for the finite-series, signed-grid oracle. -/
theorem oracle_valid (h : Expansion P U γ c a) (hs : Settings P U γ D n T)
    (witness : ∀ u, IsPoint u → ∃ s, P.offset u + P.slope u s ≤ P.old + 2 * P.τ)
    (reply : ℕ → Point I → S) (best : Minimizes P γ reply) :
    Updates.Valid P (oracle U γ D n c a reply) T := by
  refine valid_of_rounded h hs witness _ best ?_
  intro j v hv b i
  exact ⟨_, roundUp_spec hs.precision.grid_pos
    (input_bound (h.data (reply j v)) hs.precision hv b i)⟩

end OnlineMetricMatching.PathAllocation.Smooth
