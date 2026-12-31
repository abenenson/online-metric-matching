module

public import OnlineMetricMatching.Model
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Switching replayed assignments

A permutation is specified on used copies by the two assignments. Its remaining
edges are a bijection of free copies. Splicing out a used pair gives the same
translation as following alternating paths, without a choice of path ordering. This translation
lets a new simulation take over without revising past matches.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

variable {X S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

/-- Copies remaining after an assignment. -/
def free (a : Fin n → S) := univ \ used a

theorem mem_free {a : Fin n → S} {i : S} : i ∈ free a ↔ i ∉ used a := by
  simp [free]

theorem free_push (i : S) (a : Fin n → S) : free (push i a) = (free a).erase i := by
  ext s
  simp [mem_free, used_push]

variable [MetricSpace X] (v : S → X)

/-- Potential of a live translation on just the free copies. -/
def potential (a : Fin n → S) (e : Equiv.Perm S) :=
  ∑ i ∈ free a, dist (v i) (v (e i))

theorem potential_nonneg (a : Fin n → S) (e : Equiv.Perm S) : 0 ≤ potential v a e :=
  sum_nonneg fun _ _ ↦ dist_nonneg

theorem potential_push (a : Fin n → S) (e : Equiv.Perm S) {i : S} (hi : i ∉ used a) :
    dist (v i) (v (e i)) + potential v (push i a) e = potential v a e := by
  unfold potential
  rw [free_push, add_sum_erase _ (fun s ↦ dist (v s) (v (e s))) (mem_free.mpr hi)]

theorem splice (a : Fin n → S) (e : Equiv.Perm S) {i : S} (hi : i ∉ used a) (j : S) :
    potential v (push i a) ((Equiv.swap i j).trans e) ≤
      potential v a e + dist (v i) (v (e j)) := by
  let D := dist (v i) (v (e i)) + dist (v i) (v (e j))
  have hD : 0 ≤ D := add_nonneg dist_nonneg dist_nonneg
  calc
    _ ≤ ∑ s ∈ free (push i a), (dist (v s) (v (e s)) + if s = j then D else 0) := by
      apply sum_le_sum
      intro s hs
      rw [free_push] at hs
      rw [Equiv.trans_apply]
      by_cases h : s = j
      · subst s
        rw [ite_eq_left rfl, Equiv.swap_apply_right]
        dsimp [D]
        linarith [dist_triangle (v j) (v (e j)) (v (e i)),
          dist_triangle_left (v (e j)) (v (e i)) (v i)]
      · rw [ite_eq_right h, add_zero, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hs).1 h]
    _ ≤ potential v (push i a) e + D := by
      rw [sum_add_distrib, sum_ite_eq']
      exact add_le_add le_rfl (by split <;> simp [hD])
    _ = _ := by unfold D; linarith [potential_push v a e hi]

/-- Translate a new replay to the old one at the cost of the common prefix.
Every free copy common to the two assignments stays fixed. -/
theorem switch (x : Fin n → X) (a b : Fin n → S) (ha : Injective a) (hb : Injective b) :
    ∃ e : Equiv.Perm S, (∀ r, e (a r) = b r) ∧
      (∀ i ∈ free a, i ∈ free b → e i = i) ∧
      potential v a e ≤ cost v x a + cost v x b := by
  induction x using Fin.consInduction with
  | elim0 =>
    refine ⟨Equiv.refl S, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ rfl, ?_⟩
    simp [potential, cost]
  | cons y x ih =>
    obtain ⟨i, a, rfl⟩ := Fin.exists_cons a
    obtain ⟨j, b, rfl⟩ := Fin.exists_cons b
    obtain ⟨hi, ha⟩ := inj_push.mp ha
    obtain ⟨hj, hb⟩ := inj_push.mp hb
    obtain ⟨e, he, hf, hc⟩ := ih a b ha hb
    let t := e.symm j
    have ht : e t = j := e.apply_symm_apply _
    refine ⟨(Equiv.swap i t).trans e, ?_, ?_, ?_⟩
    · intro r
      cases r using Fin.cases with
      | zero => simpa using ht
      | succ r =>
        have h₁ : a r ≠ i := fun h ↦ hi (mem_used.mpr ⟨r, h⟩)
        have h₂ : a r ≠ t := fun h ↦ hj (mem_used.mpr ⟨r, (he r).symm.trans
          ((congrArg e h).trans ht)⟩)
        simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using he r
    · intro s hs hs'
      rw [free_push, mem_erase] at hs hs'
      have h := hf s hs.2 hs'.2
      have hst : s ≠ t := fun h' ↦ hs'.1 (h.symm.trans ((congrArg e h').trans ht))
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hs.1 hst, h]
    · apply (splice v a e hi t).trans
      rw [ht, cost_push, cost_push]
      linarith [dist_triangle_left (v i) (v j) y]

/-- Composing translations increases the potential by at most the switch cost. -/
theorem potential_trans {a b : Fin n → S} {e : Equiv.Perm S}
    (he : ∀ r, e (a r) = b r) (f : Equiv.Perm S) :
    potential v a (e.trans f) ≤ potential v a e + potential v b f := by
  have him : (free a).image e = free b := by
    ext i
    rw [mem_image, mem_free, mem_used]
    constructor
    · rintro ⟨s, hs, rfl⟩ ⟨r, hr⟩
      exact mem_free.mp hs (mem_used.mpr ⟨r, e.injective ((he r).trans hr)⟩)
    · intro hi
      refine ⟨e.symm i, mem_free.mpr fun h ↦ hi ?_, e.apply_symm_apply _⟩
      obtain ⟨r, hr⟩ := mem_used.mp h
      exact ⟨r, by rw [← he, hr, e.apply_symm_apply]⟩
  unfold potential
  rw [← him, sum_image e.injective.injOn, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ dist_triangle _ (v (e i)) _

end OnlineMetricMatching
