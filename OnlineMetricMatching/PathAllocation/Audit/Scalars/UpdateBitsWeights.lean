module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsHeight

/-!
# Grid reset and raw weights

`commonDenominator` constructs a single positive integer Q for all entries
and all steps. Weight j has denominator Q^j, independently of the height
of the gradient before rounding. The second part constructs the normalized
and mixed coordinates from the raw entries of any nonempty block.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.UpdateBits
open Finset LogSeries GridArithmetic RunningTime.RAM

variable {L T m D i j : ℕ} {a b q r : ℤ} {x y η γ : ℝ} {A : Type}

/-- A representation on a specified denominator, with both fields bounded. -/
def OnDen (L : ℕ) (q : ℤ) (x : ℝ) :=
  0 < q ∧ q ≤ 2 ^ L ∧ ∃ a : ℤ, |a| ≤ 2 ^ L ∧ x = (a : ℝ) / q

lemma OnDen.fits (h : OnDen L q x) : Fits L x := by
  obtain ⟨hp, hq, a, ha, he⟩ := h
  exact ⟨a, q, hp, ha, hq, he⟩

lemma OnDen.mul {K : ℕ} (h : OnDen L q x) (g : OnDen K r y) :
    OnDen (L + K) (q * r) (x * y) := by
  obtain ⟨hp, hq, a, ha, rfl⟩ := h
  obtain ⟨ht, hr, b, hb, rfl⟩ := g
  refine ⟨by positivity, ?_, a*b, ?_, by push_cast; rw [div_mul_div_comm]⟩
  · rw [pow_add]
    exact mul_le_mul hq hr ht.le (by positivity)
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

lemma OnDen.addOne (h : OnDen L q x) : OnDen (L + 1) q (1 + x) := by
  obtain ⟨hp, hq, a, ha, rfl⟩ := h
  refine ⟨hp, hq.trans (pow_le_pow_right₀ (by norm_num) (by omega)), q+a, ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_pos hp]) ha)
  · push_cast
    field_simp

/-- Rebuild a rounded value directly from the returned natural index. In
particular neither the comparison target nor its denominator is an input. -/
theorem grid_reset (hm : m ≤ L) (hd : D ≤ L) (hp : 0 < D) (hi : i ≤ 2*m) :
    OnDen L D (point m D i) := by
  have hL : (L : ℤ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  refine ⟨by positivity, le_trans (by omega) hL, (i : ℤ) - m, ?_, ?_⟩
  · exact le_trans (abs_le.mpr (by constructor <;> omega)) hL
  · simp [point]

/-- Exact update equations over a common signed grid. The input to the grid
can be an arbitrary real. The small-step condition is the usual stability
condition on the learning rate and the radius of that grid. -/
structure Run (T m D : ℕ) (η : ℝ) (w g : ℕ → A → ℝ) : Prop where
  den : 0 < D
  rate : 0 ≤ η
  small : η * ((m : ℝ) / D) ≤ 1 / 2
  init : ∀ i, w 0 i = 1
  grid : ∀ t < T, ∀ i, ∃ z index, Rounded m D z index (g t i)
  update : ∀ t < T, ∀ i, w (t+1) i = w t i * (1 + η * g t i)

variable {w g : ℕ → A → ℝ}

theorem Run.positive (h : Run T m D η w g) (hj : j ≤ T) (u : A) : 0 < w j u := by
  induction j with
  | zero => rw [h.init]; norm_num
  | succ j ih =>
    obtain ⟨z, i, hg⟩ := h.grid j hj u
    have hl := mul_le_mul_of_nonneg_left hg.2.2.1 h.rate
    rw [neg_div, mul_neg] at hl
    rw [h.update j hj]
    exact mul_pos (ih (by omega)) (by linarith [h.small])

/-- Heights of the grid value, scaled gradient, factor and every raw product.
The common Q is the learning rate denominator times the grid denominator. -/
theorem commonDenominator (h : Run T m D η w g) (he : Fits L η)
    (hm : m ≤ L) (hd : D ≤ L) :
    ∃ Q : ℤ, 0 < Q ∧
      (∀ t < T, ∀ i, OnDen L D (g t i) ∧ OnDen (L + L) Q (η * g t i) ∧
        OnDen (L + L + 1) Q (1 + η * g t i)) ∧
      ∀ j ≤ T, ∀ i, OnDen (j * (L + L + 1)) (Q ^ j) (w j i) := by
  obtain ⟨a, q, hp, ha, hq, hx⟩ := he
  have hr : OnDen L q η := ⟨hp, hq, a, ha, hx⟩
  have hD := h.den
  have hf (t : ℕ) (ht : t < T) (i : A) :
      OnDen L D (g t i) ∧ OnDen (L + L) (q * D) (η * g t i) ∧
      OnDen (L + L + 1) (q * D) (1 + η * g t i) := by
    obtain ⟨z, k, hk⟩ := h.grid t ht i
    have hg : OnDen L D (g t i) := hk.2.1.symm ▸ grid_reset hm hd hD hk.1
    exact ⟨hg, hr.mul hg, (hr.mul hg).addOne⟩
  refine ⟨q * D, by positivity, hf, ?_⟩
  intro j hj i
  induction j with
  | zero =>
    rw [h.init, pow_zero, zero_mul]
    exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  | succ j ih =>
    rw [h.update j hj, pow_succ, Nat.succ_mul]
    exact (ih (by omega)).mul (hf j hj i).2.2

/-- Initial field budget for one evaluation. Fixed data, iteration counts
and the current raw weights are the only inputs. -/
def seedBits (L T : ℕ) := L + T + T * (L + L + 1)

/-- Permitted leaves at any iteration. Previous evaluations are absent. -/
inductive Input (L T : ℕ) (w : ℕ → A → ℝ) : ℝ → Prop
  | fixed {x : ℝ} : Fits L x → Input L T w x
  | raw {j : ℕ} : j ≤ T → ∀ i, Input L T w (w j i)
  | count {j : ℕ} : j ≤ T → Input L T w j

lemma input_fits (h : Run T m D η w g) (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (hx : Input L T w x) : Fits (seedBits L T) x := by
  obtain ⟨Q, _, _, hw⟩ := commonDenominator h he hm hd
  unfold seedBits
  cases hx with
  | fixed ha => exact ha.mono (by omega)
  | raw hj i => exact (hw _ hj i).fits.mono ((Nat.mul_le_mul_right _ hj).trans (by omega))
  | count hj => exact (natFits hj).mono (by omega)

variable {I : Type} [Fintype I] [Nonempty I]

/-- Select a block by any indexing map, including a fibre of a dependent sum. -/
def share (w : ℕ → A → ℝ) (u : I → A) (j : ℕ) (i : I) :=
  w j (u i) / ∑ k, w j (u k)

/-- Mix with the uniform law on this block. -/
def mixed (γ : ℝ) (w : ℕ → A → ℝ) (u : I → A) (j : ℕ) (i : I) :=
  (1 - γ) * share w u j i + γ * (1 / (Fintype.card I : ℝ))

abbrev AtStep (L T : ℕ) (w : ℕ → A → ℝ) := Level L (Input L T w)

omit [Nonempty I] in
theorem block_prefix (hj : j ≤ T) (u : I → A) (hI : Fintype.card I ≤ L)
    (s : Finset I) : AtStep L T w 1 (∑ i ∈ s, w j (u i)) :=
  StepVal.sum s _ ((card_le_univ s).trans hI) fun _ _ ↦ Input.raw hj _

theorem share_level (h : Run T m D η w g) (hj : j ≤ T) (u : I → A)
    (hI : Fintype.card I ≤ L) (i : I) : AtStep L T w 2 (share w u j i) :=
  StepVal.div (StepVal.keep (Input.raw hj _)) (block_prefix hj u hI univ)
    (sum_pos (fun _ _ ↦ h.positive hj _) univ_nonempty)

theorem mixed_level (h : Run T m D η w g) (hj : j ≤ T) (u : I → A)
    (hI : Fintype.card I ≤ L) (i : I) (hg : Fits L γ) :
    AtStep L T w 4 (mixed γ w u j i) := by
  have hc : AtStep L T w 1 γ := StepVal.keep (Input.fixed hg)
  have hs : AtStep L T w 2 (1 - γ) := StepVal.sub StepVal.one hc
  have hu : AtStep L T w 2 (1 / (Fintype.card I : ℝ)) :=
    StepVal.div StepVal.one (StepVal.nat hI) (by positivity)
  exact StepVal.add (StepVal.mul hs (share_level h hj u hI i))
    (StepVal.mul (StepVal.keep hc) hu)

/-- A chosen-action counter at any prefix is at most the prefix length. -/
def count [DecidableEq A] (action : ℕ → A) (j : ℕ) (i : A) :=
  ((range j).filter fun t ↦ action t = i).card

theorem empirical_level {Y : Type} [DecidableEq Y] (action : ℕ → Y) (i : Y)
    (hj : j ≤ T) (hp : 0 < j) :
    AtStep L T w 1 ((count action j i : ℝ) / j) := by
  have hc : count action j i ≤ T :=
    (card_filter_le _ _).trans ((card_range j).le.trans hj)
  exact StepVal.div (Input.count hc) (Input.count hj) (by positivity)

end OnlineMetricMatching.PathAllocation.UpdateBits
