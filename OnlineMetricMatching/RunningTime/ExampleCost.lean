module

public import OnlineMetricMatching.RunningTime.Example

/-!
# Checking the expected-cost clause

The two-copy test is 5-competitive. Its first choice costs at most twice
the optimal first edge. If the choices are exchanged, the triangle inequality
pays for the second edge. The estimate holds even on the boundary of the cube.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Example

open MeasureTheory
variable {X : Type} [MetricSpace X] (v : Fin 2 → X) (ω : Tape 27) {n : ℕ}

lemma pick_le (x : X) (j : Fin 2) :
    dist x (v (pick v ω x)) ≤ 2 * dist x (v j) := by
  let u := max 0 (min 1 (ω 0))
  have hu : 0 ≤ u := le_max_left ..
  have hv : u ≤ 1 := max_le zero_le_one (min_le_left ..)
  have h₀ := dist_nonneg (x := x) (y := v 0)
  have h₁ := dist_nonneg (x := x) (y := v 1)
  have h₂ := mul_nonneg hu h₁
  have h₃ := mul_le_of_le_one_left h₁ hv
  unfold pick
  split <;> fin_cases j <;> dsimp at * <;> linarith

lemma comparison (x : Fin n → X) (h : n ≤ 2) (a : Fin n → Fin 2) (ha : Function.Injective a) :
    cost v x (labels v ω x) ≤ 5 * cost v x a := by
  match n with
  | 0 => simp [cost]
  | 1 =>
    simp [cost, labels]
    linarith [pick_le v ω (x 0) (a 0), dist_nonneg (x := x 0) (y := v (a 0))]
  | 2 =>
    let j := pick v ω (x 1)
    have hj : dist (x 1) (v j) ≤ 2 * dist (x 1) (v (a 1)) := pick_le ..
    have he : a 0 ≠ a 1 := ha.ne (by decide)
    have cases : ∀ i l m : Fin 2, l ≠ m →
        (i.rev = l ∧ i = m) ∨ (i.rev = m ∧ i = l) := by decide
    simp only [cost, Fin.sum_univ_two, labels, Fin.cons_zero, Fin.cons_one]
    have h₀ := dist_nonneg (x := x 0) (y := v (a 0))
    have h₁ := dist_nonneg (x := x 1) (y := v (a 1))
    change dist (x 0) (v j.rev) + dist (x 1) (v j) ≤ _
    rcases cases j _ _ he with ⟨h₂,h₃⟩|⟨h₂,h₃⟩
    · rw [h₂,h₃]
      linarith
    rw [h₂,h₃]
    rw [h₃] at hj
    linarith [dist_triangle (x 0) (v (a 0)) (v (a 1)),
      dist_triangle (v (a 0)) (x 1) (v (a 1)),dist_comm (v (a 0)) (x 1)]
  | _ + 3 => omega

lemma measurable_pick {Y : Type} [MeasurableSpace Y] (f : Fin 2 → Y) (x : X) :
    Measurable (fun w : Tape 27 ↦ f (pick v w x)) := by
  simp only [pick, apply_ite f]
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le measurable_const (by fun_prop)

lemma measurable_labels {Y : Type} [MeasurableSpace Y] (f : (Fin n → Fin 2) → Y)
    (x : Fin n → X) : Measurable (fun w : Tape 27 ↦ f (labels v w x)) := by
  match n with
  | 0 => simp only [labels]; exact measurable_const
  | 1 => exact measurable_pick v (fun j ↦ f (fun _ ↦ j)) (x 0)
  | _ + 2 => exact measurable_pick v (fun j ↦ f (Fin.cons j.rev (fun _ ↦ j))) (x 1)

/-- An end-to-end instance of the target predicate, with genuine product draws. -/
theorem solves : Solves twoCopies v 27 5 := by
  refine ⟨rule v, realizes v, ?_⟩
  intro n x h
  have bound (w : Tape 27) : cost v x (labels v w x) ≤ 5 * opt v x := by
    obtain ⟨a, ha, he, _⟩ := exists_optimal v x h
    rw [← he]
    exact comparison v w x (by simpa using h) a ha
  have hi : Integrable (fun w ↦ cost v x (labels v w x)) (tapeLaw 27) := by
    refine (integrable_const (5 * opt v x)).mono'
      (measurable_labels v (cost v x) x).aestronglyMeasurable ?_
    exact ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg cost_nonneg] using bound w
  refine ⟨fun i ↦ measurable_labels v (fun a ↦ (a i).val) x, hi, ?_⟩
  exact (integral_mono hi (integrable_const _) bound).trans_eq (by simp)

end OnlineMetricMatching.RunningTime.Example
