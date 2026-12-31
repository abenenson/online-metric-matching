module

public import OnlineMetricMatching.DistanceReduction.ReplayPermutation
public import Mathlib.Logic.Relation

/-!
# Alternating paths between two replay matchings

Splice the new pair of endpoints into the current permutation. This
implements the alternating path map on the free copies and remembers
the correspondence of the two assignments on the used copies. It can
be maintained as two arrays by swapping just two images at a time.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

variable {X S : Type} [DecidableEq S] {n : ℕ}

def translate : {n : ℕ} → (Fin n → S) → (Fin n → S) → Equiv.Perm S
  | 0, _, _ => Equiv.refl S
  | _+1, a, b =>
    let e := translate (Fin.tail a) (Fin.tail b)
    (Equiv.swap (a 0) (e.symm (b 0))).trans e

lemma translate_push (a b : Fin n → S) (i j : S) :
    translate (push i a) (push j b) =
      (Equiv.swap i ((translate a b).symm j)).trans (translate a b) := by
  rw [translate]
  simp [push]

variable [Fintype S] [MetricSpace X]
theorem translate_spec (v : S → X) (x : Fin n → X) (a b : Fin n → S) (ha : Injective a) (hb : Injective b) :
    let e := translate a b
    (∀ r, e (a r) = b r) ∧
      (∀ i ∈ free a, i ∈ free b → e i = i) ∧
      potential v a e ≤ cost v x a + cost v x b := by
  induction x using Fin.consInduction with
  | elim0 =>
    refine ⟨ fun i ↦ Fin.elim0 i, fun _ _ _ ↦ rfl, ?_⟩
    simp [potential, cost,translate]
  | cons y x ih =>
    obtain ⟨i, a, rfl⟩ := Fin.exists_cons a
    obtain ⟨j, b, rfl⟩ := Fin.exists_cons b
    obtain ⟨hi, ha⟩ := inj_push.mp ha
    obtain ⟨hj, hb⟩ := inj_push.mp hb
    let e := translate a b
    obtain ⟨he,hf,hc⟩ := ih a b ha hb
    let t := e.symm j
    have ht : e t = j := e.apply_symm_apply _
    rw [translate_push]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      cases r using Fin.cases with
      | zero => simp
      | succ r =>
        have h₁ : a r ≠ i := fun h ↦ hi (mem_used.mpr ⟨r, h⟩)
        have h₂ : a r ≠ t := fun h ↦ hj (mem_used.mpr ⟨r, (he r).symm.trans
          ((congrArg e h).trans ht)⟩)
        change e (Equiv.swap i t (a r)) = b r
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        exact he r
    · intro s hs hs'
      rw [free_push, mem_erase] at hs hs'
      have h := hf s hs.2 hs'.2
      have hst : s ≠ t := fun h' ↦ hs'.1 (h.symm.trans ((congrArg e h').trans ht))
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hs.1 hst, h]
    · apply (splice v a e hi t).trans
      rw [ht, cost_push, cost_push]
      linarith [dist_triangle_left (v i) (v j) y]

def chain (a b : Fin n → S) := Relation.ReflTransGen (fun x y ↦ ∃ i, b i = x ∧ a i = y)

omit [DecidableEq S] [Fintype S] in
lemma chain_push {a b : Fin n → S} {x y : S} (i j : S) (h : chain a b x y) :
    chain (push i a) (push j b) x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨l,hb,ha⟩ := e
    exact ih.tail ⟨l.succ,hb,ha⟩

theorem translate_chain (a b : Fin n → S) (ha : Injective a) (hb : Injective b)
    (x : S) (hx : x ∈ free a) : chain a b x (translate a b x) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    obtain ⟨i,a,rfl⟩ := Fin.exists_cons a
    obtain ⟨j,b,rfl⟩ := Fin.exists_cons b
    obtain ⟨hi,ha⟩ := inj_push.mp ha
    obtain ⟨hj,hb⟩ := inj_push.mp hb
    rw [free_push,mem_erase] at hx
    have ht := chain_push i j (ih a b ha hb x hx.2)
    rw [translate_push,Equiv.trans_apply]
    by_cases he : x = (translate a b).symm j
    · rw [he,Equiv.swap_apply_right]
      rw [he,Equiv.apply_symm_apply] at ht
      exact (ht.tail ⟨0,rfl,rfl⟩).trans (chain_push i j (ih a b ha hb i (mem_free.mpr hi)))
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 he]
    exact ht

end OnlineMetricMatching.RunningTime.Doubling
