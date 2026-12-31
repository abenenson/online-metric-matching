module

public import OnlineMetricMatching.Guides.PricedOptima

/-!
# Price progress

Each increment compares two consecutive optimal costs. Deleting the newest
request gives nonnegativity, and telescoping leaves one offline comparison. The derivative
argument uses this increment as a function of one price coordinate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open Finset Function
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {b : ℕ}
  (s : S → X) (θ : X → ℝ) (x : Fin b → X) (hb : b ≤ Fintype.card S)

def value := sInf (priced s x θ '' {a | Injective a})

include hb in
theorem attain :
    ∃ a, Injective a ∧ priced s x θ a = value s θ x ∧
      ∀ a', Injective a' → priced s x θ a ≤ priced s x θ a' := by
  obtain ⟨a, ha, hl⟩ := Set.exists_min_image {a : Fin b → S | Injective a}
    (priced s x θ) (Set.toFinite _) (feasible hb)
  refine ⟨a, ha, Eq.symm (IsLeast.csInf_eq ⟨⟨a, ha, rfl⟩, ?_⟩), hl⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hl d hd

theorem value_le {a : Fin b → S} (ha : Injective a) : value s θ x ≤ priced s x θ a := by
  obtain ⟨_, _, he, hl⟩ := attain s θ x (by simpa using Fintype.card_le_of_injective a ha)
  exact he.ge.trans (hl _ ha)

omit [Fintype S] in
theorem priced_push (a : Fin b → S) (y : X) (i : S) :
    priced s (push y x) θ (push i a) = dist y (s i) + θ (s i) + priced s x θ a := by
  rw [priced, cost_push, Fin.sum_univ_succ, priced]
  simp only [push, Fin.cons_zero, Fin.cons_succ]
  ring

theorem progress_sum :
    (∑ i, progress s θ x hb i) = value s θ x - ∑ i, θ (x i) := by
  induction x using Fin.consInduction with
  | elim0 =>
    obtain ⟨a, _, ha, _⟩ := attain s θ Fin.elim0 hb
    rw [← ha]
    simp [priced, cost]
  | cons y x ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i ↦ θ (push y x i))]
    simp only [progress, push, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail_cons]
    rw [ih (Nat.le_of_succ_le hb)]
    unfold value
    ring

/-- Deletion bound, including prices on coin faces. -/
theorem progress_nonneg (hθ : LipschitzWith 1 θ) (i : Fin b) :
    0 ≤ progress s θ x hb i := by
  induction x using Fin.consInduction with
  | elim0 => exact Fin.elim0 i
  | cons y x ih =>
    cases i using Fin.cases with
    | succ i => simpa [progress, push] using ih (Nat.le_of_succ_le hb) i
    | zero =>
      simp only [progress, Fin.cases_zero, Fin.cons_zero, Fin.tail_cons]
      change 0 ≤ value s θ (push y x) - value s θ x - θ y
      obtain ⟨a, ha, he, _⟩ := attain s θ (push y x) hb
      obtain ⟨j, d, rfl⟩ := Fin.exists_cons a
      rw [← he, priced_push]
      have h := hθ.dist_le_mul y (s j)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      linarith [(abs_le.mp h).2, value_le s θ x (inj_push.mp ha).2]

/-- The total increment is at most twice the offline cost for a normalized price. -/
theorem sum_progress_le (hθ : LipschitzWith 1 θ) :
    (∑ i, progress s θ x hb i) ≤ 2 * opt s x := by
  obtain ⟨a, ha, he, _⟩ := exists_optimal s x hb
  rw [progress_sum, ← he]
  apply (sub_le_sub_right (value_le s θ x ha) _).trans
  rw [priced, add_sub_assoc, ← sum_sub_distrib, two_mul]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  have h := hθ.dist_le_mul (x i) (s (a i))
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  linarith [(abs_le.mp h).1]

end OnlineMetricMatching.Guides
