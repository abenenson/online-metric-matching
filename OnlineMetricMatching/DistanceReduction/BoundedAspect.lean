module

public import OnlineMetricMatching.DistanceReduction.ComponentSimulation

/-!
# From bounded aspect to bounded replay cost

The replay estimate turns a guarantee on each component into the phase bound used in the
reduction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function
open scoped Classical

/-- A common ratio for occupied metrics of aspect at most k squared,
with the global parameter retained even for smaller supplies. -/
def SmallAspect (k : ℕ) (C : ℝ) : Prop :=
  ∀ (X S : Type) [MetricSpace X] [Finite X] [Fintype S] (v : S → X),
    Surjective v → Fintype.card S ≤ k →
    (∃ t : ℝ, 0 < t ∧ ∀ x y : X, x ≠ y →
      t ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2 * t) →
    ∃ p : Algorithm X S, Competitive v p C

namespace Local
variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X} {n : ℕ} {B C : ℝ}
  [Fintype X] [Fintype (Part X B)]

omit [Fintype X] in
theorem sum_opt (x : Fin n → X) (h : n ≤ Fintype.card S) (hb : opt v x ≤ B) :
    ∑ c : Part X B, opt (supply v c) (input S x c) ≤ 2 * B := by
  obtain ⟨a, hi, he, _⟩ := exists_optimal v x h
  have hn := (opt_nonneg (v := v) (x := x) h).trans hb
  have ha := he.le.trans hb
  let f := fun i ↦ dist (x i) (v (a i)) + B / Fintype.card S
  calc
    _ ≤ ∑ c : Part X B, ∑ j, f ((rows x c).atPos j) := by
      apply sum_le_sum
      intro c _
      apply (opt_le (restrict_inj ha hi c)).trans
      exact sum_le_sum fun j _ ↦ raised_le hn _ _
    _ = ∑ i, f i := Slice.sum_select (label B ∘ x) f
    _ = cost v x a + n * (B / Fintype.card S) := by
      simp [f, cost, sum_add_distrib]
    _ ≤ _ := by
      have ht : (n : ℝ) * (B / Fintype.card S) ≤ B := by
        by_cases hz : Fintype.card S = 0
        · simpa [hz] using hn
        have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Nat.pos_of_ne_zero hz
        calc
          _ ≤ (Fintype.card S : ℝ) * (B / Fintype.card S) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
          _ = B := by field_simp
      linarith

omit [Fintype X] in
theorem sum_play (x : Fin n → X) (h : n ≤ Fintype.card S) (hb : opt v x ≤ B)
    (p : Policies v B) :
    cost v x (play p x h hb) ≤
      ∑ c, cost (supply v c) (input S x c) ((p c).run (input S x c) (fits h hb c)) := by
  unfold cost
  rw [← Slice.sum_select (label B ∘ x)]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro j _
  rw [play_eq]
  exact le_raised (input S x c j) (supply v c _)

omit [Fintype (Part X B)] in
theorem cell_algorithm (hv : Surjective v) (hs : SmallAspect (Fintype.card S) C)
    (hn : 0 ≤ B) (c : Part X B) :
    ∃ p : Algorithm (Point S c) (Index v c), Competitive (supply v c) p C := by
  apply hs
  · intro x
    obtain ⟨i, hi⟩ := hv x.point
    exact ⟨⟨i, by rw [hi]; exact x.inside⟩, Cell.ext_point hi⟩
  · exact Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ label B (v i) = c))
  · rcases hn.eq_or_lt with hz|hp
    · refine ⟨1, one_pos, fun x y h ↦ ?_⟩
      have ht := component_diameter hn (x.inside.trans y.inside.symm)
      conv_rhs at ht => rw [← hz, mul_zero]
      exact (h (Cell.ext_point (dist_eq_zero.mp (le_antisymm ht dist_nonneg)))).elim
    · have hpos : 0 < Fintype.card S := by
        obtain ⟨z⟩ : Nonempty X := by
          exact SimpleGraph.nonempty_connectedComponent_iff.mp ⟨c⟩
        exact Fintype.card_pos_iff.mpr ⟨(hv z).choose⟩
      exact ⟨B / Fintype.card S, by positivity, aspect (Fintype.card_le_of_surjective v hv) hp⟩

/-- An input-independent lottery for every fixed nonnegative budget. -/
theorem simulation (hv : Surjective v) (hs : SmallAspect (Fintype.card S) C)
    (hc : 0 ≤ C) (hn : 0 ≤ B) :
    ∃ p : Lottery (Policies v B), ∀ {n : ℕ} (x : Fin n → X)
      (h : n ≤ Fintype.card S) (hb : opt v x ≤ B),
      p.mean (fun r ↦ cost v x (play r x h hb)) ≤ 2 * C * B := by
  choose q hq using cell_algorithm hv hs hn
  refine ⟨Lottery.joint q, ?_⟩
  intro n x h hb
  apply ((Lottery.joint q).mono (sum_play x h hb)).trans
  rw [Lottery.mean_sum]
  calc
    _ ≤ ∑ c : Part X B, C * opt (supply v c) (input S x c) := by
      apply sum_le_sum
      intro c _
      rw [Lottery.marginal q c (fun r ↦ cost (supply v c) (input S x c)
        (r.run (input S x c) (fits h hb c)))]
      exact hq c _ _
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (sum_opt x h hb) hc]

end Local
end OnlineMetricMatching
