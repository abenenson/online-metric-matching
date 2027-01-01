module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.MatrixAtoms

/-!
# Polynomial bounds for the count penalties

`card_le` counts tests on the actual possible branches. `c_mem` bounds the
multipliers, and `capped` bounds the canonical coefficients from the range
of each residual before enforcing feasibility.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.MatrixAtoms

open Finset Updates Planes AffineTests
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

variable {P : ℕ} {U : ℝ}

/-- Each nonroot vertex has one discrepancy per row and site. Each possible
count adds a test per row, a test per site and two group tests. -/
theorem card_le (hP : 1000 ≤ P) (hcap : ∑ x, G.cap x ≤ P)
    (hR : Fintype.card R ≤ P) (hX : Fintype.card X ≤ P)
    (hV : Fintype.card G.H.Vertex ≤ P) : Fintype.card (Ix G) ≤ P ^ 10 := by
  have he : Fintype.card (Edge G) ≤ P := by
    unfold Edge
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans hV
  have hc (v : Edge G) : Fintype.card (Count G v) ≤ 2 * P :=
    (CountIndex.card_le _ _ _).trans ((Nat.add_le_add_right
      ((cellCap_le _ _).trans hcap) 1).trans (by omega))
  simp only [Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
  calc
    _ ≤ P * (P * P) + ∑ _ : Edge G, 2 * P * (4 * P) :=
      Nat.add_le_add (Nat.mul_le_mul he (Nat.mul_le_mul hR hX))
        (sum_le_sum fun v _ ↦ Nat.mul_le_mul (hc v) (by omega))
    _ ≤ P * (P * P) + P * (2 * P * (4 * P)) := by
      rw [sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    _ = 9 * P ^ 3 := by ring
    _ ≤ P * P ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = P ^ 4 := by ring
    _ ≤ P ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)

/-- The two penalty coefficients need no geometric hypotheses. -/
theorem c_mem (hP : 1000 ≤ P) (hR : Fintype.card R ≤ P)
    (h₁ : G.B₁ ∈ Set.Icc 0 ((P : ℝ) ^ 14)) (h₂ : G.B₂ ∈ Set.Icc 0 ((P : ℝ) ^ 30))
    (j : Ix G) : c G j ∈ Set.Icc 0 ((P : ℝ) ^ 50) := by
  have hp : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  cases j with
  | inl j =>
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h₁.1, ?_⟩
    calc
      _ ≤ (P : ℝ) * P ^ 14 :=
        mul_le_mul (Nat.cast_le.mpr hR) h₁.2 h₁.1 (Nat.cast_nonneg _)
      _ = (P : ℝ) ^ 15 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp (by decide)
  | inr j => exact ⟨h₂.1, h₂.2.trans (pow_le_pow_right₀ hp (by decide))⟩

private theorem sum_mem {J : Type} [Fintype J] {f : J → ℝ} {M : ℝ}
    (hj : Fintype.card J ≤ P) (hm : 0 ≤ M) (hf : ∀ j, f j ∈ Set.Icc 0 M) :
    (∑ j, f j) ∈ Set.Icc 0 ((P : ℝ) * M) := by
  refine ⟨sum_nonneg fun j _ ↦ (hf j).1, ?_⟩
  apply (sum_le_card_nsmul _ _ M (fun j _ ↦ (hf j).2)).trans
  rw [card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hm

private theorem diff_le {x y M : ℝ} (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M) :
    |x - y| ≤ M :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ hy.1).trans hx.2, (sub_le_self _ hx.1).trans hy.2⟩

private theorem scale_mem {s w : ℝ} (hs : s ∈ Set.Icc 0 (P : ℝ))
    (hw : w ∈ Set.Icc 0 1) : s * w ∈ Set.Icc 0 (P : ℝ) :=
  ⟨mul_nonneg hs.1 hw.1, (mul_le_of_le_one_right hs.1 hw.2).trans hs.2⟩

variable (v : G.H.Vertex) (b : Count G v) {u : Point G.I}

private theorem leaf_mem (hR : Fintype.card R ≤ P) (hu : IsPoint u) (x : X) :
    (∑ r, entry G v b r x u) ∈ Set.Icc 0 (P : ℝ) := by
  simpa only [mul_one] using sum_mem (f := fun r ↦ entry G v b r x u) hR zero_le_one
    (fun r ↦ (GameProduct.counts u hu).matrix_mem v b r x)

private theorem group_le (hR : Fintype.card R ≤ P)
    (hX : Fintype.card X ≤ P) (hp : 1 ≤ (P : ℝ)) (d : Bool) (hu : IsPoint u) :
    |group G v b d u| ≤ (P : ℝ) ^ 2 := by
  let mask := if d then G.H.cell v else fun x ↦ ¬G.H.cell v x
  have hm (x : X) : (∑ r, entry G v b r x u) * mark (mask x) ∈ Set.Icc 0 (P : ℝ) :=
    scale_mem (leaf_mem G v b hR hu x) (by unfold mark; split <;> simp)
  rw [pow_two]
  apply diff_le (sum_mem hX (Nat.cast_nonneg _) hm)
  have hi := Nat.le_of_lt_succ b.val.isLt
  have ht : cellCap G.cap (G.H.cell v) - b.val.val ≤ Fintype.card R := b.property.1
  have hi' : ((cellCap G.cap (G.H.cell v) : ℝ) - b.val.val) ∈
      Set.Icc 0 (Fintype.card R : ℝ) := by
    rw [← Nat.cast_sub hi]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ht⟩
  have hr : (Fintype.card R : ℝ) ≤ P := Nat.cast_le.mpr hR
  have hs : (if d then (cellCap G.cap (G.H.cell v) : ℝ) - b.val.val
      else Fintype.card R - ((cellCap G.cap (G.H.cell v) : ℝ) - b.val.val)) ∈
      Set.Icc 0 (P : ℝ) := by
    split
    · exact ⟨hi'.1, hi'.2.trans hr⟩
    · exact ⟨sub_nonneg.mpr hi'.2, (sub_le_self _ hi'.1).trans hr⟩
  have hw := scale_mem hs ((GameProduct.counts u hu).count_mem v b)
  exact ⟨hw.1, hw.2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hp)⟩

private theorem small {G : SampleGame.Data X R n k} [∀ i, Nonempty (G.I i)]
    {F : Point G.I → ℝ} {M : ℝ} (hm : 2 * M ≤ U)
    (h : ∀ w, IsPoint w → |F w| ≤ M) : Smooth.Small U (canonical F) :=
  fun i j ↦ (small_canonical h i j).trans hm

variable [∀ i, Nonempty (G.I i)]

/-- Canonical differences are bounded using only valid observations, including
on branches with zero count weight and nonzero joint rows. -/
theorem capped (hP : 1000 ≤ P) (hcap : ∑ x, G.cap x ≤ P)
    (hR : Fintype.card R ≤ P) (hX : Fintype.card X ≤ P) (hU : (P : ℝ) ^ 60 ≤ U)
    (j : Ix G) : Smooth.Capped U (a G j) := by
  have hp : 2 ≤ (P : ℝ) := by exact_mod_cast (show 2 ≤ P by omega)
  have hp' : 1 ≤ (P : ℝ) := le_trans (by norm_num) hp
  have hu₂ : 2 * (P : ℝ) ^ 2 ≤ U := calc
    _ ≤ (P : ℝ) * P ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = (P : ℝ) ^ 3 := by ring
    _ ≤ U := (pow_le_pow_right₀ hp' (by decide : 3 ≤ 60)).trans hU
  have hu₁ : 2 * (P : ℝ) ≤ U :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hp' (by decide : 2 ≠ 0)) zero_le_two).trans hu₂
  rcases j with ⟨w, r, x⟩ | ⟨w, i, r | x | d⟩
  · refine small (F := gap G w r x)
      ((mul_le_mul_of_nonneg_left hp' zero_le_two).trans hu₁) fun z hz ↦ ?_
    let C := GameProduct.counts z hz
    exact diff_le (C.marginal_mem w r x) (C.common_mem r x)
  · refine small (F := row G w i r) hu₁ fun z hz ↦ ?_
    let C := GameProduct.counts z hz
    have hm := sum_mem hX zero_le_one (fun x ↦ C.matrix_mem w i r x)
    rw [mul_one] at hm
    exact diff_le hm ⟨(C.count_mem w i).1, (C.count_mem w i).2.trans hp'⟩
  · refine small (F := site G w i x) hu₁ fun z hz ↦ ?_
    have hx : G.cap x ≤ P :=
      (single_le_sum (f := G.cap) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans hcap
    exact diff_le (leaf_mem G w i hR hz x)
      (scale_mem ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hx⟩
        ((GameProduct.counts z hz).count_mem w i))
  · exact small (F := group G w i d) hu₂ fun _ hz ↦ group_le G w i hR hX hp' d hz

end OnlineMetricMatching.PathAllocation.MatrixAtoms
