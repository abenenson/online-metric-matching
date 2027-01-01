module

public import OnlineMetricMatching.PathAllocation.Service.Envelope
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Changing the type of prefix rows

Pull the local assignments and the common row table back along the same
equivalence. Counts are unchanged sample by sample. An offer carries one
row label, so its paths need no relabeling beyond that first coordinate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Envelope

open SampleTree (H depth)
open SampleMenu (O)
open SampleParameters (beta delta rho)
open SampleLift (tree state base)
open scoped Classical

variable {R R' X V : Type} [Fintype R] [Fintype R'] [Fintype X] {cap : X → ℕ}

section Laws
variable (e : R ≃ R') {cell : V → X → Prop}

/-- The relabeling preserves occupation at every site in every realization. -/
abbrev pullLocal (L : LocalLaw cap R') : LocalLaw cap R where
  I := L.I
  P := L.P
  A i r := L.A i (e r)
  feasible i x := (e.sum_comp (fun r ↦ mark (L.A i r = x))).le.trans (L.feasible i x)

private theorem pull_count (L : LocalLaw cap R') (s : X → Prop) :
    (pullLocal e L).count s = L.count s := by
  funext i
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  rw [LocalLaw.count_cast, LocalLaw.count_cast, remaining_eq, remaining_eq]
  exact congrArg (fun t : ℝ ↦ (cellCap cap s : ℝ) - t) (e.sum_comp fun r ↦ mark (s (L.A i r)))

/-- Preserve every sample space and probability, changing only the labels of rows. -/
def pullLaws (L : SeparateLaws cap cell R') : SeparateLaws cap cell R where
  law v := pullLocal e (L.law v)
  μ r := L.μ (e r)

variable (L : SeparateLaws cap cell R')

theorem pull_marginal (v : V) (r : R) :
    ((pullLaws e L).law v).marginal r = (L.law v).marginal (e r) := rfl

theorem pull_tree {m : ℕ} (T : LiftTree V (Fin m)) :
    (pullLaws e L).tree T = L.tree T := by
  have ht (v : V) : (pullLaws e L).tails v = L.tails v := by
    change ((pullLocal e (L.law v)).countLaw (cell v)).tail = ((L.law v).countLaw (cell v)).tail
    unfold LocalLaw.countLaw
    rw [pull_count]
  simp only [SeparateLaws.tree, ht, Fintype.card_congr e]

theorem pull_error [Fintype V] {m : ℕ} (T : LiftTree V (Fin m)) :
    (pullLaws e L).E T = L.E T := by
  exact Finset.sum_congr rfl fun v _ ↦ e.sum_comp (L.rowError v)

end Laws

section Offers
variable {U U' I N : Type} [Fintype U] [Fintype U'] [Fintype I] [Fintype N] [Fintype V]
  (a : U ≃ U') (A : LiftState V U' I) (T : LiftTree V N) (y : V → U' → V → V → ℝ)

/-- Only the offer fields change. The geometry and all paths stay fixed. -/
private def pullState : LiftState V U I where
  S := A.S
  dead := A.dead
  count := A.count
  routes v := { A.routes v with
    edge := fun u ↦ (A.routes v).edge (a u)
    cap := fun u ↦ (A.routes v).cap (a u)
    weight := fun u ↦ (A.routes v).weight (a u) }

omit [Fintype I] in
private theorem pull_plans (hy : LiftPlans T A y) :
    LiftPlans T (pullState a A) (fun v u ↦ y v (a u)) := by
  intro v hv
  have h := hy v hv
  refine ⟨fun u ↦ h.nonneg (a u), fun u ↦ h.support (a u),
    fun u ↦ h.feasible.nonneg (a u), fun u ↦ h.feasible.support (a u),
    fun u ↦ h.feasible.offer (a u), ?_⟩
  intro t
  exact (a.sum_comp (fun u ↦ collapse (y v) u t)).le.trans (h.feasible.terminal t)

private theorem pull_value (β δ ρ : ℝ) (f : V → ℝ) :
    liftValue T (pullState a A) β δ ρ f (fun v u ↦ y v (a u)) =
      liftValue T A β δ ρ f y := by
  unfold liftValue
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  congr 1
  unfold LiftRoutes.reward routeReward
  exact Fintype.sum_equiv (a.prodCongr (Equiv.refl I)) _ _ fun _ ↦ rfl

end Offers

variable [Nonempty X] [MetricSpace X]
  {n : ℕ} {D : SiteMetric X} {ω : Tape X (n+1)} {m k : ℕ}
  {xs : R' → X} {charge : R' → X → ℝ} {B₁ : ℝ} {S : Finset X} {z : X → ℝ} {p : ℝ}

omit [Nonempty X] in
/-- The sampled menu reads the row label only through its site and common law. -/
private theorem pull_state (e : R ≃ R') (L : SeparateLaws cap (H D ω).cell R')
    (k J : ℕ) (xs : R' → X) (S : Finset X) :
    state D ω k J (xs ∘ e) (pullLaws e L) S =
      pullState (e.prodCongr (Equiv.refl (SampleMenu.Local n k))) (state D ω k J xs L S) :=
  rfl

theorem Upper.of_reindex (e : R ≃ R')
    (h : Upper D ω m k cap (xs ∘ e) (charge ∘ e) B₁ S z p) :
    Upper D ω m k cap xs charge B₁ S z p := by
  intro laws f y hf hy
  let a : O R n k ≃ O R' n k := e.prodCongr (Equiv.refl _)
  have hp : LiftPlans (tree D ω m (pullLaws e laws))
      (state D ω k (depth k) (xs ∘ e) (pullLaws e laws) S) (fun v u ↦ y v (a u)) := by
    rw [tree, pull_tree, pull_state]
    exact pull_plans a _ _ _ hy
  have hu := h (pullLaws e laws) f _ hf hp
  have hc : ∑ r, ((pullLaws e laws).μ r).avg ((charge ∘ e) r) =
      ∑ r, (laws.μ r).avg (charge r) := e.sum_comp (fun r ↦ (laws.μ r).avg (charge r))
  rw [tree, pull_tree, pull_state, pull_value, hc, Fintype.card_congr e, pull_error] at hu
  exact hu

/-- This applies in particular to a surviving subtype of rows indexed by a finite ordinal. -/
theorem Upper.reindex (h : Upper D ω m k cap xs charge B₁ S z p) (e : R ≃ R') :
    Upper D ω m k cap (xs ∘ e) (charge ∘ e) B₁ S z p := by
  apply Upper.of_reindex e.symm
  simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using h

theorem upper_reindex_iff (e : R ≃ R') :
    Upper D ω m k cap (xs ∘ e) (charge ∘ e) B₁ S z p ↔ Upper D ω m k cap xs charge B₁ S z p :=
  ⟨Upper.of_reindex e, fun h ↦ h.reindex e⟩

/-- After deleting any one row, index the survivors in their original order. -/
theorem upper_delete_iff {t : ℕ} (r : Fin (t+1)) (x : Fin (t+1) → X)
    (c : Fin (t+1) → X → ℝ) :
    Upper D ω m k cap (fun j : {j // j ≠ r} ↦ x j.val) (fun j ↦ c j.val) B₁ S z p ↔
    Upper D ω m k cap (x ∘ r.succAbove) (c ∘ r.succAbove) B₁ S z p := by
  have he : (fun j : {j // j ≠ r} ↦ j.val) ∘ finSuccAboveEquiv r = r.succAbove := by
    funext i
    simp only [Function.comp_apply, finSuccAboveEquiv_apply]
  rw [← he, ← Function.comp_assoc, ← Function.comp_assoc]
  exact (upper_reindex_iff (finSuccAboveEquiv r)).symm

end OnlineMetricMatching.PathAllocation.Envelope
