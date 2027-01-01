module

public import OnlineMetricMatching.PathAllocation.Solver.GameMinimizer
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBits

/-!
# Arithmetic of the sample game iterator

The finite series at the selected action obeys the grid search precondition
whenever the current weights are positive. The rounded value in turn keeps
the next weights positive. This induction needs only the action tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OracleBits

open Updates SolverSettings RunningTime.RAM

/-- One bound for the block sizes, reciprocal rates and signed grid offset. -/
def cap (U : ℕ) := U + gammaDen U + etaDen U + D U + mag U * D U

/-- From the current raw weights, four levels suffice for the mixed point. -/
def bits (U : ℕ) := UpdateBits.height (cap U) (UpdateBits.seedBits (cap U) (T U)) 4

theorem cap_poly {u : ℕ → ℕ} (hu : Poly u) : Poly (fun k ↦ cap (u k)) :=
  (((hu.add (gammaDen_poly hu)).add (etaDen_poly hu)).add (D_poly hu)).add
    ((mag_poly hu).mul (D_poly hu))

theorem bits_poly {u : ℕ → ℕ} (hu : Poly u) : Poly (fun k ↦ bits (u k)) := by
  have h := cap_poly hu
  have t := T_poly hu
  exact UpdateBits.height_poly h ((h.add t).add (t.mul ((h.add h).add (Poly.const 1)))) 4

theorem poly : Poly bits := bits_poly Poly.input

theorem precision {U : ℕ} (hU : 2 ≤ U) :
    Smooth.Precision U (Smooth.mixLimit U) (D U) (SolverSettings.n U) := by
  have hu : (2 : ℝ) ≤ U := by exact_mod_cast hU
  obtain ⟨hp, ho⟩ := Smooth.mixLimit_range hu
  exact ⟨hu, hp, ho, (denominator_eq U).le, (terms_eq U).le⟩

theorem small {U : ℕ} (hU : 2 ≤ U) :
    1 / (etaDen U : ℝ) * (((mag U * D U : ℕ) : ℝ) / D U) ≤ 1 / 2 := by
  have hd := (precision hU).grid_pos
  have he := (denominators_pos hU).2
  have hu : (2 : ℝ) ≤ U := by exact_mod_cast hU
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity), one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by norm_num), etaDen]
  push_cast
  have hs : (1 : ℝ) ≤ (U : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((mag U : ℝ) + 1)),
    Nat.cast_nonneg (α := ℝ) (mag U)]

private theorem index_le {m d i l : ℕ} {x q r : ℝ} (hd : 0 < d)
    (h : GridArithmetic.Rounded m d x i q) (g : GridArithmetic.Rounded m d x l r) :
    i ≤ l := by
  have ht := h.2.2.2.2.2.trans_le (add_le_add g.2.2.2.2.1 le_rfl)
  rw [h.2.1, g.2.1] at ht
  unfold GridArithmetic.point at ht
  rw [← add_div, div_lt_div_iff_of_pos_right (by positivity)] at ht
  have : (i : ℝ) < (l : ℝ) + 1 := by linarith only [ht]
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R] [ScanOrder X]
  {n k : ℕ} (G : SampleGame.Data X R n k) (hS : G.S.Nonempty)
  {J : Type} [Fintype J] (U : ℕ) (c : ↥G.S → J → ℝ) (a : ↥G.S → J → Planes.Atom G.I)

local notation "𝒪" => (G.solver hS U c a)
local notation "η" => (1 / (etaDen U : ℝ))
local notation "γ" => (1 / (gammaDen U : ℝ))

/-- The value passed to the grid search after choosing the actual reply. -/
def gridInput (j : ℕ) (b) (i : G.I b) : ℝ :=
  Smooth.approxGradient (c ((𝒪).action η j)) (a ((𝒪).action η j)) γ
    ((𝒪).point η j) (SolverSettings.n U) b i

local notation "z" => gridInput G hS U c a

variable [∀ b, Nonempty (G.I b)] (hU : 2 ≤ U) (hc : ∀ s, Smooth.Data U (c s) (a s))

include hU hc

private theorem input_of_valid {j : ℕ} (hv : IsPoint ((𝒪).point η j)) (b) (i : G.I b) :
    |z j b i| ≤ mag U := by
  have h := Smooth.input_bound (hc ((𝒪).action η j)) (precision hU) hv b i
  rw [limit_eq, mixLimit_eq] at h
  exact h

private theorem round_of_valid {j : ℕ} (hv : IsPoint ((𝒪).point η j)) (b) (i : G.I b) :
    GridArithmetic.Rounded (mag U * D U) (D U) (z j b i)
      (Smooth.index (mag U) (D U) (z j b i)) ((𝒪).gradient η j b i) := by
  rw [G.solver_gradient]
  exact Smooth.roundUp_spec (precision hU).grid_pos (input_of_valid G hS U c a hU hc hv b i)

/-- Even a continuation beyond the requested horizon has positive weights. -/
theorem positive (j : ℕ) : ∀ b i, 0 < (𝒪).weights η j b i := by
  induction j with
  | zero => exact fun _ _ ↦ one_pos
  | succ j ih =>
    have hv : IsPoint ((𝒪).point η j) := fun b ↦ normalize_prob (ih b)
    intro b i
    have hr := round_of_valid G hS U c a hU hc hv b i
    have hl := mul_le_mul_of_nonneg_left hr.2.2.1 (show 0 ≤ η by positivity)
    rw [neg_div, mul_neg] at hl
    rw [G.solver_step]
    exact mul_pos (ih b i) (by linarith only [hl, small hU])

theorem point_valid (j : ℕ) : IsPoint ((𝒪).point η j) :=
  fun b ↦ normalize_prob (positive G hS U c a hU hc j b)

theorem input_bound (j : ℕ) (b) (i : G.I b) : |z j b i| ≤ mag U :=
  input_of_valid G hS U c a hU hc (point_valid G hS U c a hU hc j) b i

/-- The exact index, grid equation, range and one-sided error at every round. -/
theorem round_spec (j : ℕ) (b) (i : G.I b) :
    GridArithmetic.Rounded (mag U * D U) (D U) (z j b i)
      (Smooth.index (mag U) (D U) (z j b i)) ((𝒪).gradient η j b i) :=
  round_of_valid G hS U c a hU hc (point_valid G hS U c a hU hc j) b i

/-- Identify both fields returned by any evaluation of the grid command
whose input is the selected finite approximation. -/
theorem round_eq (j : ℕ) (b) (i : G.I b) {l : ℕ} {q : ℝ}
    (h : GridArithmetic.Rounded (mag U * D U) (D U) (z j b i) l q) :
    l = Smooth.index (mag U) (D U) (z j b i) ∧ q = (𝒪).gradient η j b i := by
  have hd := (precision hU).grid_pos
  have g := round_spec G hS U c a hU hc j b i
  have e := le_antisymm (index_le hd h g) (index_le hd g h)
  exact ⟨e, by rw [h.2.1, e, g.2.1]⟩

local notation "W" => (fun j ↦ Sigma.uncurry (Oracle.weights 𝒪 η j))
local notation "F" => (fun j ↦ Sigma.uncurry (Oracle.gradient 𝒪 η j))

/-- Bind the common-denominator analysis to the actual dependent coordinates. -/
theorem run : UpdateBits.Run (T U) (mag U * D U) (D U) η W F :=
  ⟨(precision hU).grid_pos, by positivity, small hU, fun u ↦ G.solver_initial hS U c a u.1 u.2,
    fun j _ u ↦ ⟨_, _, round_spec G hS U c a hU hc j u.1 u.2⟩,
    fun j _ u ↦ G.solver_step hS U c a j u.1 u.2⟩

open UpdateBits

/-- Common field bound for the actual iterator. A prefix may be taken in
any enumeration. The final point is included even when no further gradient
is requested. Apply `UpdateBits.reduced` to obtain canonical rationals. -/
structure Heights : Prop where
  weight : ∀ j ≤ T U, ∀ b i, Fits (bits U) ((𝒪).weights η j b i)
  gradient : ∀ j < T U, ∀ b i, Fits (bits U) ((𝒪).gradient η j b i)
  scaled : ∀ j < T U, ∀ b i, Fits (bits U) (η * (𝒪).gradient η j b i)
  factor : ∀ j < T U, ∀ b i, Fits (bits U) (1 + η * (𝒪).gradient η j b i)
  partialSum : ∀ j ≤ T U, ∀ b (s : Finset (G.I b)),
    Fits (bits U) (∑ i ∈ s, (𝒪).weights η j b i)
  den_pos : ∀ j ≤ T U, ∀ b, 0 < ∑ i, (𝒪).weights η j b i
  share : ∀ j ≤ T U, ∀ b i, Fits (bits U) ((𝒪).point η j b i)
  mixed : ∀ j ≤ T U, ∀ b i, Fits (bits U) (Planes.mix γ ((𝒪).point η j) b i)

theorem heights (he : (∑ b, Fintype.card (G.I b)) ≤ U) : Heights G hS U c a := by
  have hr := run G hS U c a hU hc
  have hm : mag U * D U ≤ cap U := by unfold cap; omega
  have hd : D U ≤ cap U := by unfold cap; omega
  obtain ⟨hp, hq⟩ := denominators_pos hU
  have heta : Fits (cap U) η :=
    (natFits (show etaDen U ≤ cap U by unfold cap; omega)).inv (by positivity)
  have hgamma : Fits (cap U) γ :=
    (natFits (show gammaDen U ≤ cap U by unfold cap; omega)).inv (by positivity)
  have hcard (b) : Fintype.card (G.I b) ≤ cap U :=
    (Finset.single_le_sum (f := fun l ↦ Fintype.card (G.I l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans (he.trans (by unfold cap; omega))
  let u := fun b (i : G.I b) ↦ (⟨b, i⟩ : Σ l, G.I l)
  have bound (e : ℕ) (hle : e ≤ 4) {x : ℝ} (hx : AtStep (cap U) (T U) W e x) :
      Fits (bits U) x :=
    level_fits (fun _ h ↦ input_fits hr heta hm hd h) (liftLevel hx hle)
  obtain ⟨_, _, hg, _⟩ := commonDenominator hr heta hm hd
  have grad (j) (hj : j < T U) (b) (i : G.I b) :
      Input (cap U) (T U) W ((𝒪).gradient η j b i) :=
    Input.fixed (hg j hj (u b i)).1.fits
  have scaled (j) (hj : j < T U) (b) (i : G.I b) :
      AtStep (cap U) (T U) W 1 (η * (𝒪).gradient η j b i) :=
    StepVal.mul (Input.fixed heta) (grad j hj b i)
  exact ⟨fun _ hj b i ↦ bound 0 (by decide) (Input.raw hj (u b i)),
    fun j hj b i ↦ bound 0 (by decide) (grad j hj b i),
    fun j hj b i ↦ bound 1 (by decide) (scaled j hj b i),
    fun j hj b i ↦ bound 2 (by decide) (StepVal.add StepVal.one (scaled j hj b i)),
    fun _ hj b s ↦ bound 1 (by decide) (block_prefix hj (u b) (hcard b) s),
    fun j _ b ↦ Finset.sum_pos (fun i _ ↦ positive G hS U c a hU hc j b i) Finset.univ_nonempty,
    fun _ hj b i ↦ bound 2 (by decide) (share_level hr hj (u b) (hcard b) i),
    fun _ hj b i ↦ bound 4 le_rfl (mixed_level hr hj (u b) (hcard b) i hgamma)⟩

end OnlineMetricMatching.PathAllocation.OracleBits
