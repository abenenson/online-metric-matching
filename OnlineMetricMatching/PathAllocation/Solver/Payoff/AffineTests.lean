module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracleTransfer

/-!
# Recovering affine arguments from valid evaluations

`canonical` uses the uniform point and a point mass in one block at a time.
`Affine.eval_canonical` proves exact recovery on the product of simplexes.
`small_canonical` bounds every coefficient using just the range on that product.
`separated_sum`, `separated_compl_sum` and `separated_route_sum` give the lower
bounds at uniformity for count tails, their complements and route flows.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.AffineTests

open Finset Updates Planes Smooth

variable {B : Type} {I : B → Type} [∀ b, Fintype (I b)]

/-- Use the point mass at `i` in block `b`, leaving all other blocks uniform. -/
def probe (b : B) (i : I b) : Point I := by
  classical
  exact Function.update (uniform I) b (fun j ↦ if j = i then 1 else 0)

/-- All observations used to extract coefficients are on the product of simplexes. -/
theorem probe_valid [∀ b, Nonempty (I b)] (b : B) (i : I b) :
    IsPoint (probe b i) := by
  classical
  intro c
  by_cases h : c = b
  · subst c
    rw [probe, Function.update_self]
    exact ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp⟩
  rw [probe, Function.update_of_ne h]
  exact uniform_valid c

/-- Extend a scalar defined with a validity proof. Its off-domain value is immaterial. -/
def extend (F : ∀ u : Point I, IsPoint u → ℝ) (u : Point I) : ℝ := by
  classical
  exact if h : IsPoint u then F u h else 0

@[simp] theorem extend_apply (F : ∀ u : Point I, IsPoint u → ℝ) {u : Point I}
    (hu : IsPoint u) : extend F u = F u hu := by
  simp [extend, hu]

/-- One reference evaluation and one difference per entry. -/
def canonical (F : Point I → ℝ) : Form I :=
  ⟨F (uniform I), fun b i ↦ F (probe b i) - F (uniform I)⟩

/-- A bound on the observations suffices even before establishing affinity. -/
theorem small_canonical [∀ b, Nonempty (I b)] {F : Point I → ℝ} {M : ℝ}
    (h : ∀ u, IsPoint u → |F u| ≤ M) : Small (2 * M) (canonical F) := by
  intro b i
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ (probe_valid b i)) (h _ uniform_valid))

variable [Fintype B] {F G : Point I → ℝ} {u : Point I}

/-- Only values on valid arrays need agree with an affine expression. -/
def Affine (F : Point I → ℝ) : Prop := ∃ f : Form I, ∀ u, IsPoint u → f.eval u = F u

/-- In one block a probe subtracts the uniform mean from each coefficient. -/
theorem canonical_coeff [∀ b, Nonempty (I b)] {f : Form I}
    (hf : ∀ u, IsPoint u → f.eval u = F u) (b : B) (i : I b) :
    (canonical F).coeff b i = f.coeff b i - ∑ j, f.coeff b j * uniform I b j := by
  classical
  change F (probe b i) - F (uniform I) = _
  rw [← hf _ (probe_valid b i), ← hf _ uniform_valid, Form.eval_sub, gain,
    sum_eq_single_of_mem b (mem_univ b)]
  · simp [probe, mul_sub, sum_sub_distrib, mul_ite]
  · intro c _ h
    simp [probe, Function.update_of_ne h]

/-- Unit mass cancels the subtracted mean separately in every block. -/
theorem Affine.eval_canonical [∀ b, Nonempty (I b)] (hF : Affine F) (hu : IsPoint u) :
    (canonical F).eval u = F u := by
  obtain ⟨f, hf⟩ := hF
  rw [Form.eval, ← hf _ hu, eq_comm, ← sub_eq_iff_eq_add',
    show (canonical F).const = f.eval (uniform I) from (hf _ uniform_valid).symm,
    Form.eval_sub, gain]
  apply sum_congr rfl
  intro b _
  simp only [canonical_coeff hf, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, (hu b).2, mul_one]

namespace Affine

/-- Change the expression away from the product, for example when using `extend`. -/
theorem congr (hF : Affine F) (h : ∀ u, IsPoint u → F u = G u) : Affine G := by
  obtain ⟨f, hf⟩ := hF
  exact ⟨f, fun u hu ↦ (hf u hu).trans (h u hu)⟩

/-- Constants are affine. -/
theorem const (r : ℝ) : Affine (I := I) (fun _ ↦ r) :=
  ⟨⟨r, fun _ _ ↦ 0⟩, fun u _ ↦ by simp [Form.eval]⟩

/-- Projection onto any entry of any block. -/
theorem coord (b : B) (i : I b) : Affine (I := I) (fun u ↦ u b i) := by
  classical
  let d : Point I := Function.update (fun _ _ ↦ 0) b (fun j ↦ if j = i then 1 else 0)
  refine ⟨⟨0, d⟩, fun u _ ↦ ?_⟩
  rw [Form.eval, zero_add, sum_eq_single_of_mem b (mem_univ b)]
  · simp [d, ite_mul]
  · intro c _ h
    simp [d, Function.update_of_ne h]

/-- Add two affine expressions. -/
theorem add (hF : Affine F) (hG : Affine G) : Affine (fun u ↦ F u + G u) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  refine ⟨⟨f.const + g.const, fun b i ↦ f.coeff b i + g.coeff b i⟩, fun u hu ↦ ?_⟩
  simp only [← hf u hu, ← hg u hu, Form.eval, add_mul, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- Scale by any fixed real. -/
theorem smul (r : ℝ) (hF : Affine F) : Affine (fun u ↦ r * F u) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨⟨r * f.const, fun b i ↦ r * f.coeff b i⟩, fun u hu ↦ ?_⟩
  simp [← hf u hu, Form.eval, mul_add, mul_sum, mul_assoc]

/-- A constant factor on the right. -/
theorem mul_const (hF : Affine F) (r : ℝ) : Affine (fun u ↦ F u * r) :=
  (hF.smul r).congr fun _ _ ↦ mul_comm _ _

/-- Division by a fixed denominator, with the usual total division convention. -/
theorem div_const (hF : Affine F) (r : ℝ) : Affine (fun u ↦ F u / r) :=
  (hF.mul_const r⁻¹).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm

/-- Negate an affine expression. -/
theorem neg (hF : Affine F) : Affine (fun u ↦ -F u) :=
  (hF.smul (-1)).congr fun _ _ ↦ neg_one_mul _

/-- Subtract two affine expressions. -/
theorem sub (hF : Affine F) (hG : Affine G) : Affine (fun u ↦ F u - G u) :=
  (hF.add hG.neg).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

/-- The test may depend on the indices but is fixed across input points. -/
theorem ite (p : Prop) [Decidable p] (hF : Affine F) (hG : Affine G) :
    Affine (fun u ↦ if p then F u else G u) := by
  by_cases h : p
  · simpa [h] using hF
  · simpa [h] using hG

/-- Summands need only be affine for indices that occur. -/
theorem sum {J : Type*} (s : Finset J) {f : J → Point I → ℝ}
    (hf : ∀ j ∈ s, Affine (f j)) : Affine (fun u ↦ ∑ j ∈ s, f j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (I := I) 0
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add (ih fun k hk ↦ hf k (mem_insert_of_mem hk))

/-- The inner index type may depend on the outer index. -/
theorem sum₂ {J : Type*} {K : J → Type*} (s : Finset J) (t : ∀ j, Finset (K j))
    {f : ∀ j, K j → Point I → ℝ} (hf : ∀ j ∈ s, ∀ k ∈ t j, Affine (f j k)) :
    Affine (fun u ↦ ∑ j ∈ s, ∑ k ∈ t j, f j k u) :=
  sum s (f := fun j u ↦ ∑ k ∈ t j, f j k u) fun j hj ↦ sum (t j) (hf j hj)

end Affine

variable [∀ b, Nonempty (I b)] {U r ω : ℝ}

omit [Fintype B] in
/-- Changing how an expression is extended off the product changes no stored data. -/
theorem canonical_congr (h : ∀ u, IsPoint u → F u = G u) : canonical F = canonical G := by
  unfold canonical
  simp only [h _ uniform_valid, h _ (probe_valid _ _)]

omit [∀ b, Nonempty (I b)] in
/-- A mask is a fixed subset of the entries of one block. -/
theorem Affine.mask (b : B) (s : Finset (I b)) :
    Affine (I := I) (fun u ↦ ∑ i ∈ s, u b i) :=
  Affine.sum s (f := fun i u ↦ u b i) fun i _ ↦ Affine.coord b i

/-- Range of a scaled mask, including the empty mask and scale zero. -/
theorem scaled_sum_mem (b : B) (s : Finset (I b)) (hr : 0 ≤ r) (hu : IsPoint u) :
    (canonical (I := I) (fun w ↦ r * ∑ i ∈ s, w b i)).eval u ∈ Set.Icc 0 r := by
  rw [((Affine.mask b s).smul r).eval_canonical hu]
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ ↦ (hu b).1 i)
  rw [(hu b).2] at h
  exact ⟨mul_nonneg hr (sum_nonneg fun i _ ↦ (hu b).1 i), mul_le_of_le_one_right hr h⟩

/-- One selected entry already supplies the lower bound. No reciprocal bound is needed
when the scale is zero. -/
theorem separated_scaled_sum (b : B) (s : Finset (I b)) (hr : 0 ≤ r)
    (hU : 0 < r → (Fintype.card (I b) : ℝ) * r⁻¹ ≤ U) :
    Separated U (canonical (I := I) (fun u ↦ r * ∑ i ∈ s, u b i)) := by
  unfold Separated
  rw [((Affine.mask b s).smul r).eval_canonical uniform_valid]
  rcases hr.eq_or_lt with e | e
  · left
    rw [← e, zero_mul]
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · left
    simp [h]
  right
  have hp : 0 < (Fintype.card (I b) : ℝ) * r⁻¹ := by positivity
  calc
    1 / U ≤ 1 / ((Fintype.card (I b) : ℝ) * r⁻¹) := one_div_le_one_div_of_le hp (hU e)
    _ = r * uniform I b i := by simp [uniform, one_div, mul_inv_rev]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (single_le_sum (f := uniform I b) (fun j _ ↦ (uniform_valid b).1 j) hi) hr

/-- A count tail is either zero at uniformity or at least the reciprocal block size. -/
theorem separated_sum (b : B) (s : Finset (I b)) (hU : (Fintype.card (I b) : ℝ) ≤ U) :
    Separated U (canonical (I := I) (fun u ↦ ∑ i ∈ s, u b i)) := by
  simpa using separated_scaled_sum b s (U := U) zero_le_one (fun _ ↦ by simpa using hU)

/-- The complementary tail is the sum over the remaining entries. -/
theorem separated_compl_sum (b : B) (s : Finset (I b)) (hU : (Fintype.card (I b) : ℝ) ≤ U) :
    Separated U (canonical (I := I) (fun u ↦ ∑ i ∈ s, u b i)).compl := by
  classical
  have h := separated_sum b sᶜ hU
  have hsum := (sum_add_sum_compl s (uniform I b)).trans (uniform_valid b).2
  unfold Separated at h ⊢
  rw [Form.eval_compl, (Affine.mask b s).eval_canonical uniform_valid,
    sub_eq_of_eq_add' hsum.symm]
  rwa [(Affine.mask b sᶜ).eval_canonical uniform_valid] at h

/-- Route flow with weight `ω`. The cap can absorb the product of the block size
and the reciprocal weight, even when the mask omits every route. -/
theorem separated_route_sum (b : B) (s : Finset (I b)) (hw : 0 ≤ ω)
    (hU : 0 < ω → (Fintype.card (I b) : ℝ) * ω⁻¹ ≤ U) :
    Separated U (canonical (I := I) (fun u ↦ 2 * ω * ∑ i ∈ s, u b i)) := by
  refine separated_scaled_sum b s (by positivity) fun h ↦ ?_
  have hp : 0 < ω := pos_of_mul_pos_right h (by norm_num)
  apply le_trans _ (hU hp)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hp (by linarith)) (by positivity)

end OnlineMetricMatching.PathAllocation.AffineTests
