module

public import OnlineMetricMatching.Model

/-!
# Restricting histories to a component

The enumeration keeps chronological order. Each extension either leaves the
subsequence alone or prepends a single entry. This lets the component rules operate online as
requests from other components arrive.
-/

@[expose] public section
namespace OnlineMetricMatching
open Finset Function
variable {n : ℕ} {ι : Type} [DecidableEq ι]

/-- An injectively indexed subsequence of a history. -/
structure Slice (n : ℕ) where
  len : ℕ
  atPos : Fin len → Fin n
  inj : Injective atPos

namespace Slice

def skip (s : Slice n) : Slice (n + 1) :=
  ⟨s.len, Fin.succ ∘ s.atPos, (Fin.succ_injective _).comp s.inj⟩

def keep (s : Slice n) : Slice (n + 1) :=
  ⟨s.len + 1, push 0 s.skip.atPos, Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨j, h⟩; exact Fin.succ_ne_zero _ h, s.skip.inj⟩⟩

/-- Subsequence of requests of a given color. -/
def select (c : ι) : {n : ℕ} → (Fin n → ι) → Slice n
  | 0, _ => ⟨0, Fin.elim0, injective_of_subsingleton _⟩
  | _ + 1, q =>
    let s := select c (Fin.tail q)
    if q 0 = c then s.keep else s.skip

theorem select_push (c i : ι) (q : Fin n → ι) :
    select c (push i q) = if i = c then (select c q).keep else (select c q).skip := by
  rw [select]
  simp [push]

theorem occurs (c : ι) (q : Fin n → ι) (r : Fin n) :
    (∃ j, (select c q).atPos j = r) ↔ q r = c := by
  induction q using Fin.consInduction with
  | elim0 => exact Fin.elim0 r
  | cons i q ih =>
    rw [select_push]
    by_cases h : i = c
    · rw [ite_eq_left h]
      change (∃ j, push 0 (select c q).skip.atPos j = r) ↔ _
      cases r using Fin.cases with
      | zero => exact iff_of_true ⟨0, rfl⟩ h
      | succ r =>
        rw [Fin.exists_fin_succ]
        change (0 = r.succ ∨ _) ↔ _
        simpa [push, skip, (Fin.succ_ne_zero r).symm] using ih r
    · rw [ite_eq_right h]
      cases r using Fin.cases with
      | zero => simp [skip, h]
      | succ r => simpa [skip] using ih r

theorem color (c : ι) (q : Fin n → ι) (j : Fin (select c q).len) :
    q ((select c q).atPos j) = c := (occurs _ _ _).mp ⟨j, rfl⟩

theorem sum_select [Fintype ι] (q : Fin n → ι) (f : Fin n → ℝ) :
    ∑ c, ∑ j, f ((select c q).atPos j) = ∑ i, f i := by
  rw [← sum_fiberwise univ q f]
  apply sum_congr rfl
  intro c _
  have he : univ.image (select c q).atPos = univ.filter (fun r ↦ q r = c) := by
    ext r
    simp [occurs]
  rw [← he, sum_image (select c q).inj.injOn]

/-- Assemble local answers into a function on the whole history. -/
theorem assemble {S : Type} (q : Fin n → ι) (a : ∀ c, Fin (select c q).len → S) :
    ∃ b : Fin n → S, ∀ c j, b ((select c q).atPos j) = a c j := by
  have h (i : Fin n) := (occurs (q i) q i).mpr rfl
  refine ⟨fun i ↦ a (q i) (h i).choose, ?_⟩
  suffices ∀ i c (j : Fin (select c q).len), (select c q).atPos j = i →
      a (q i) (h i).choose = a c j from fun c j ↦ this _ c j rfl
  intro i c j hj
  have he := (occurs c q i).mp ⟨j, hj⟩
  subst c
  exact congrArg _ ((select _ q).inj ((h i).choose_spec.trans hj.symm))

end Slice
end OnlineMetricMatching
