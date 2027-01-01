module

public import OnlineMetricMatching.PathAllocation.Lift.SampleLiftData
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParameters
import Mathlib.Tactic.GCongr

/-!
# Size of the sampled route table

The range defining the vertices counts occupied names only. The offer count
includes both missing entries and all choices of a second radius. The same
bound controls the price of every vertex relative to the root.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRouteBounds

open Finset SampleTree SampleParameters
open scoped Classical

/-- Common real bound for the dimensions and coefficients of the route table. -/
def u (k : ℕ) : ℝ := (k + 1 : ℝ) ^ 100

variable {k : ℕ}

theorem pow_le_u {j : ℕ} (hj : j ≤ 100) : (k + 1 : ℝ) ^ j ≤ u k :=
  pow_le_pow_right₀ (by simp) hj

private theorem cast_le {n j : ℕ} (hn : n ≤ (k+1)^j) (hj : j ≤ 100) : (n : ℝ) ≤ u k :=
  le_trans (by exact_mod_cast hn : (n : ℝ) ≤ (k + 1 : ℝ)^j) (pow_le_u hj)

variable (h : Bounds k)
include h

private theorem large_k : 53 ≤ k := by
  have hl : 64 ≤ L k := by exact_mod_cast h.large
  have := h.growth.integer
  have := h.growth.rounds
  omega

theorem base_large : 32 ≤ (k + 1 : ℝ) := by
  have : 32 ≤ k + 1 := by have := large_k h; omega
  exact_mod_cast this

theorem constant_le : 32 ≤ u k :=
  (base_large h).trans (by simpa using (pow_le_u (k := k) (j := 1) (by decide)))

private theorem mesh_le : top k + 2 ≤ (k+1)^2 := by
  have := h.growth.mesh
  have := large_k h
  nlinarith

private theorem layers_le : topLevel k + 1 + 1 ≤ (k+1)^2 :=
  (show topLevel k + 2 ≤ top k + 2 from Nat.add_le_add_right h.growth.indices 2).trans
    (mesh_le h)

/-- Number of levels, including the finest level. -/
theorem levels_le : ((topLevel k + 1 : ℕ) : ℝ) ≤ u k :=
  cast_le (le_trans (Nat.le_succ _) (layers_le h)) (by decide)

private theorem height_le : (L k : ℝ) ≤ (k + 1 : ℝ)^2 := by
  have hL : L k ≤ (k+1)^2 := by
    have := h.growth.integer
    have := h.growth.rounds
    have := large_k h
    nlinarith
  exact_mod_cast hL

theorem beta_inv : (beta k)⁻¹ ≤ u k := by
  rw [beta, one_div, inv_inv]
  calc
    _ ≤ ((k + 1 : ℝ)^2)^5 := by gcongr; exact height_le h
    _ ≤ u k := by rw [← pow_mul]; exact pow_le_u (by decide)

theorem delta_inv : (delta k)⁻¹ ≤ u k := by
  rw [delta, one_div, inv_inv]
  have hb := base_large h
  calc
    _ ≤ 16 * (k + 1 : ℝ)^2 := by linarith [h.height, h.large, height_le h]
    _ ≤ (k + 1 : ℝ)^3 := by
      rw [pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ u k := pow_le_u (by decide)

/-- Full menu including absent quotes, independently of the observed laws. -/
theorem card_offer {R : Type} [Fintype R] (hr : Fintype.card R ≤ k^10) :
    (Fintype.card (SampleMenu.O R (topLevel k) k) : ℝ) ≤ u k := by
  apply cast_le (j := 17) _ (by decide)
  unfold SampleMenu.O SampleMenu.Local SampleMenu.Choice SampleMenu.B
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    exponents, card_range]
  have hm := mesh_le h
  have hl := layers_le h
  have hb : 1 ≤ (k+1)^6 := one_le_pow₀ (by omega)
  calc
    _ ≤ (k+1)^10 * (1 + (k+1)^2 * ((k+1)^2 * (k+1)^2)) := by
      gcongr
      · exact hr.trans (by gcongr; omega)
      all_goals omega
    _ = (k+1)^10 * (1 + (k+1)^6) := by ring
    _ ≤ (k+1)^10 * ((k+1) * (k+1)^6) := by
      gcongr
      nlinarith [large_k h]
    _ = _ := by ring

variable {X : Type} [Fintype X] (D : SiteMetric X) (w : Tape X (topLevel k+1))

private theorem vertex_count (hx : Fintype.card X ≤ k) :
    Fintype.card (H D w).Vertex ≤ (k+1)^3 := by
  calc
    _ ≤ Fintype.card (Fin (topLevel k + 1 + 1) × X) := by
      refine Fintype.card_le_of_surjective (fun p ↦ (H D w).node p.1.val p.2) ?_
      exact fun v ↦ ⟨(⟨_, Nat.lt_succ_of_le ((H D w).present v).1⟩, (H D w).site v),
        (H D w).node_site v⟩
    _ ≤ (k+1)^2 * (k+1) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (layers_le h) (by omega)
    _ = _ := by ring

/-- Number of occupied vertices, including the root. -/
theorem card_vertex (hx : Fintype.card X ≤ k) :
    (Fintype.card (H D w).Vertex : ℝ) ≤ u k :=
  cast_le (vertex_count h D w hx) (by decide)

/-- Every possible extension gets its own step, even for unavailable sites. -/
theorem card_step (hx : Fintype.card X ≤ k) :
    (Fintype.card ((H D w).Vertex ⊕ X) : ℝ) ≤ u k := by
  apply cast_le (j := 4) _ (by decide)
  rw [Fintype.card_sum, pow_succ]
  have hc := vertex_count h D w hx
  have hb : 1 ≤ (k+1)^3 := one_le_pow₀ (by omega)
  nlinarith

theorem diameter_le : 64/3 * (k : ℝ)^2 ≤ u k := by
  refine le_trans ?_ (pow_le_u (k := k) (j := 3) (by decide))
  rw [pow_succ' _ 2]
  gcongr <;> linarith [base_large h]

/-- The geometric diameter estimate applies to internal vertices as well. -/
theorem dist_le (v t : (H D w).Vertex) :
    (H D w).dist v t ≤ 64/3 * (k : ℝ)^2 :=
  SampleLift.diameter D h.positive w v t

/-- The normalized price range leaves room for a full movement term. -/
theorem twice_diameter_le : 2 * (64/3 * (k : ℝ)^2) ≤ u k := by
  refine le_trans ?_ (pow_le_u (k := k) (j := 4) (by decide))
  rw [show 4 = 2 + 2 from rfl, pow_add, ← mul_assoc]
  gcongr <;> nlinarith [base_large h]

variable [Nonempty X] {f : (H D w).Vertex → ℝ} (hf : PriceLip (H D w).dist f)
include hf

private theorem normalized (v : (H D w).Vertex) :
    |f v - f (H D w).root| ≤ 64/3 * (k : ℝ)^2 := by
  have hu := (hf v (H D w).root).trans (dist_le h D w _ _)
  have hl := (hf (H D w).root v).trans (dist_le h D w _ _)
  exact abs_le.mpr ⟨by linarith,hu⟩

/-- Normalization works for an arbitrary Lipschitz price. -/
theorem price_le (v : (H D w).Vertex) : |f v - f (H D w).root| ≤ u k :=
  (normalized h D w hf v).trans (diameter_le h)

/-- Every root-normalized coordinate fits in the half-size interval. -/
theorem price_half (v : (H D w).Vertex) : |f v - f (H D w).root| ≤ u k / 2 := by
  linarith [normalized h D w hf v, twice_diameter_le h]

/-- A normalized vertex price plus any movement charge up to full distance. -/
theorem movement_le (v t : (H D w).Vertex) {a : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ (H D w).dist v t) :
    |f t - f (H D w).root + a| ≤ u k := by
  have hp := abs_le.mp (normalized h D w hf t)
  have hd := hu.trans (dist_le h D w v t)
  have hb := twice_diameter_le h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Full extension prices for any vertex and physical site. -/
theorem full_le (v : (H D w).Vertex) (y : X) :
    |f ((H D w).leaf y) - f (H D w).root + (H D w).dist v ((H D w).leaf y)| ≤ u k :=
  movement_le h D w hf _ _ ((H D w).dist_nonneg _ _) le_rfl

/-- Half-distance reply prices at physical sites. -/
theorem half_le (x y : X) :
    |f ((H D w).leaf y) - f (H D w).root +
      (H D w).dist ((H D w).leaf x) ((H D w).leaf y) / 2| ≤ u k := by
  have hn := (H D w).dist_nonneg ((H D w).leaf x) ((H D w).leaf y)
  exact movement_le h D w hf ((H D w).leaf x) _ (by linarith) (by linarith)

end OnlineMetricMatching.PathAllocation.SampleRouteBounds
