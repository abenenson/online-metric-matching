module

public import OnlineMetricMatching.PathAllocation.Solver.GameProduct

/-!
# Dimension and initialization of the game product

The two dimension terms in the update bound are the block count and the sum of
block sizes. Count blocks can have different sizes at different vertices. Route
blocks always include all ordered pairs plus a dummy, regardless of eligibility.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.GameProduct
open Finset Fintype
open scoped Classical

variable {X V : Type} [Fintype V]

section
variable {R O : Type} [Fintype R]

theorem card_block [Fintype O] :
    Fintype.card (Block R V O) =
      Fintype.card V + (Fintype.card R + (Fintype.card V +
        (Fintype.card V * Fintype.card R + Fintype.card V * Fintype.card O))) := by
  rw [Fintype.card_congr blockEquiv]
  simp only [card_sum, card_prod]

/-- Split a sum using the same block order as the projections. -/
theorem sum_blocks [Fintype O] {M : Type*} [AddCommMonoid M] (g : Block R V O → M) :
    ∑ b, g b = (∑ v, g (.price v)) + ((∑ r, g (.common r)) +
      ((∑ v, g (.count v)) + ((∑ v, ∑ r, g (.branch v r)) +
        ∑ v, ∑ o, g (.route v o)))) := by
  rw [← blockEquiv.symm.sum_comp g]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl
end

variable [Fintype X] (cap : X → ℕ) (cell : V → X → Prop) (R O : Type) [Fintype R]

omit [Fintype V] in
theorem nonempty [Nonempty X] (h : Fintype.card R ≤ ∑ x, cap x) :
    ∀ b, Nonempty (I cap cell R O b)
  | .price _ => ⟨true⟩
  | .common _ => inferInstanceAs (Nonempty X)
  | .count v => CountIndex.nonempty (cell v) h
  | .branch v _ => by
    have := CountIndex.nonempty (cell v) h
    exact inferInstanceAs (Nonempty (CountIndex cap (cell v) (Fintype.card R) × X))
  | .route _ _ => ⟨none⟩

local notation "C[" v "]" => CountIndex cap (cell v) (Fintype.card R)

theorem entries [Fintype O] :
    ∑ b, Fintype.card (I cap cell R O b) =
      Fintype.card V * 2 + (Fintype.card R * Fintype.card X +
        ∑ v, (Fintype.card C[v] + Fintype.card R * Fintype.card (C[v] × X))) +
      Fintype.card V * (Fintype.card O * (Fintype.card V * Fintype.card V + 1)) := by
  rw [sum_blocks]
  change (∑ _ : V, Fintype.card Bool) + ((∑ _ : R, Fintype.card X) +
    ((∑ v, Fintype.card C[v]) + ((∑ v, ∑ _ : R, Fintype.card (C[v] × X)) +
      ∑ _ : V, ∑ _ : O, Fintype.card (Option (V × V))))) = _
  simp only [card_bool, card_option, card_prod, sum_const, card_univ, smul_eq_mul,
    sum_add_distrib, add_assoc]

/-- Polynomial in the site, row, vertex and offer counts and total capacity. -/
theorem entries_le [Fintype O] :
    ∑ b, Fintype.card (I cap cell R O b) ≤
      Fintype.card V * 2 + (Fintype.card R * Fintype.card X +
        Fintype.card V * (((∑ x, cap x) + 1) +
          Fintype.card R * (((∑ x, cap x) + 1) * Fintype.card X))) +
      Fintype.card V * (Fintype.card O * (Fintype.card V * Fintype.card V + 1)) := by
  rw [entries]
  exact Nat.add_le_add_right (Nat.add_le_add_left (CountCoordinates.entries_le cap cell R) _) _

/-- The initial point assigns equal mass within each block. -/
def uniform : Point cap cell R O :=
  fun b _ ↦ 1 / (Fintype.card (I cap cell R O b) : ℝ)

theorem normalize_one :
    (fun b ↦ Updates.normalize (fun _ : I cap cell R O b ↦ 1)) = uniform cap cell R O := by
  funext b i
  simp [Updates.normalize, uniform]

theorem uniform_isPoint [Nonempty X] (h : Fintype.card R ≤ ∑ x, cap x) :
    Updates.IsPoint (uniform cap cell R O) := by
  rw [← normalize_one]
  intro b
  have := nonempty cap cell R O h b
  exact Updates.normalize_prob (fun _ ↦ zero_lt_one)

@[simp] theorem sign_uniform (v : V) (j : Bool) :
    sign (uniform cap cell R O) v j = 1 / 2 := by
  change 1 / (Fintype.card Bool : ℝ) = _
  simp

@[simp] theorem common_uniform (r : R) (x : X) :
    common (uniform cap cell R O) r x = 1 / (Fintype.card X : ℝ) := rfl

@[simp] theorem count_uniform (v : V) (i : C[v]) :
    count (uniform cap cell R O) v i = 1 / (Fintype.card C[v] : ℝ) := rfl

@[simp] theorem branch_uniform (v : V) (r : R) (j : C[v] × X) :
    branch (uniform cap cell R O) v r j = 1 / (Fintype.card (C[v] × X) : ℝ) := rfl

@[simp] theorem flow_uniform (v : V) (o : O) (j : Option (V × V)) :
    flow (uniform cap cell R O) v o j = 1 / (Fintype.card (Option (V × V)) : ℝ) := rfl

end OnlineMetricMatching.PathAllocation.GameProduct
