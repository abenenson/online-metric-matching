module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgram
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsHeight

/-!
# Rational heights of the chronological marker

The scan only selects among rounded costs and level thresholds. Its height
therefore stays fixed as levels accumulate. `output_fits` adds room for the
final rescaling and floor, and `H_poly` bounds the common height in k alone.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkHeights

open ArrayMarkProgram LocalArrays TwoPass RunningTime.RAM UpdateBits

/-- Height before the final rescaling, including the largest dyadic level. -/
def scanHeight (k : ℕ) : ℕ := 10 * (10 + k ^ 2) + 2 * k ^ 3

/-- Common height for the initial, intermediate and final marker writes. -/
def H (k : ℕ) : ℕ := k + (6 * (10 + k ^ 2) + scanHeight k)

/-- The common height is polynomial in the number of copies. -/
theorem H_poly : Poly H := by
  have base := (Poly.const 10).add (Poly.input.pow 2)
  have scan : Poly scanHeight := ((Poly.const 10).mul base).add ((Poly.const 2).mul
    (Poly.input.pow 3))
  exact Poly.input.add (((Poly.const 6).mul base).add scan)

private theorem max_fits {b : ℕ} {x y : ℝ} (hx : Fits b x) (hy : Fits b y) :
    Fits b (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

private theorem factor_fits (k : ℕ) : Fits (10 + k ^ 2) (K₀ k)⁻¹ := by
  have h : markParameter k ≤ 10 + k ^ 2 :=
    Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) _
  have hp : 0 < K₀ k := by rw [K₀_eq_clog]; positivity
  rw [← one_div]
  exact Fits.inv (by rw [← markParameter_cast]; exact natFits h) hp

private theorem threshold_scan {k l : ℕ} (hl : l ≤ markTop k) :
    Fits (scanHeight k) (threshold k l) := by
  have top : markTop k ≤ 2 * k ^ 3 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have two : Fits 1 2 := ⟨2, 1, by norm_num⟩
  exact (((factor_fits k).pow 10).mul (two.pow l)).mono (by unfold scanHeight; omega)

/-- Every tested level has a rational threshold of the common height. -/
theorem threshold_fits {k l : ℕ} (hl : l ≤ markTop k) : Fits (H k) (threshold k l) :=
  (threshold_scan hl).mono (by unfold H; omega)

variable {X : Type} [MetricSpace X] {n b : ℕ} {u : Input} (E : Env X n u b)
  (hc : ∀ i, ∃ d : ℕ, d ≤ u.k ^ 2 ∧ E.a i = d)

include hc

private theorem a_scan (i : Fin n) : Fits (scanHeight u.k) (E.a i) := by
  obtain ⟨d, hd, eq⟩ := hc i
  rw [eq]
  exact (natFits hd).mono (by unfold scanHeight; omega)

/-- The first sweep writes rounded auxiliary costs. -/
theorem a_fits (i : Fin n) : Fits (H u.k) (E.a i) :=
  (a_scan E hc i).mono (by unfold H; omega)

variable [Nonempty X]

private theorem running_scan {p : ℕ} (hp : p ≤ markTop u.k + 1) (i : Fin n) :
    Fits (scanHeight u.k) (E.running p i) := by
  induction p with
  | zero => exact a_scan E hc i
  | succ p ih =>
    have prev := ih (by omega)
    rw [Env.running, Env.advance]
    split
    · exact max_fits prev (threshold_scan (Nat.le_of_succ_le_succ hp))
    · exact prev

/-- The height bound holds at every prefix, including the last level. -/
theorem running_fits {p : ℕ} (hp : p ≤ markTop u.k + 1) (i : Fin n) :
    Fits (H u.k) (E.running p i) :=
  (running_scan E hc hp i).mono (by unfold H; omega)

/-- The final write selects between the reciprocal floor and the rescaled maximum. -/
theorem output_fits (i : Fin n) : Fits (H u.k) (E.output i) := by
  rw [Env.output, rowScale, ← running_end E i]
  apply max_fits
  · rw [← one_div]
    exact ((natFits (le_refl u.k)).inv (Nat.cast_pos.mpr E.pos)).mono (Nat.le_add_right ..)
  · exact (((factor_fits u.k).pow 6).mul (running_scan E hc le_rfl i)).mono (Nat.le_add_left ..)

end OnlineMetricMatching.PathAllocation.ArrayMarkHeights
