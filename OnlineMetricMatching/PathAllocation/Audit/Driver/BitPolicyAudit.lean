module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitLocalCall
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitServiceData
public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayCleanPolicy

/-!
# A uniform bit audit for cleaned component policies

`ArrayPolicy.cleanPolicy_audit` uses one height at size `k + b + T` for every component,
prefix and numbering. Each call starts on the outer grid and restores it on return.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPolicy

open LocalArrays Local RunningTime RunningTime.Doubling
open scoped Classical

/-- Dominate all smaller arguments even if the given function oscillates. -/
private theorem cover {f : ℕ → ℕ} (hf : RAM.Poly f) :
    ∃ g, RAM.Poly g ∧ ∀ i j, i ≤ j → f i ≤ g j := by
  obtain ⟨a, d, h⟩ := hf
  refine ⟨_, (RAM.Poly.const a).mul ((RAM.Poly.input.add (.const 1)).pow d), ?_⟩
  exact fun i j le ↦ (h i).trans
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) d))

private theorem common_height {f B A : ℕ → ℕ} (hf : RAM.Poly f) (hB : RAM.Poly B)
    (hA : RAM.Poly A) :
    ∃ height, RAM.Poly height ∧
      (∀ k b T, inputBits (k+b) + k + T + 1 ≤ height (k+b+T)) ∧
      ∀ k b T, f (inputBits (k+b) + k + T + 1 + budget B k + A k) ≤ height (k+b+T) := by
  obtain ⟨I, hi, li⟩ := cover inputBits_poly
  obtain ⟨D, hd, ld⟩ := cover ((budget_poly hB).add hA)
  obtain ⟨F, hf', lf⟩ := cover hf
  let z := fun n ↦ I n + n + 1 + D n
  have hz : RAM.Poly z := ((hi.add RAM.Poly.input).add (.const 1)).add hd
  have base (k b T : ℕ) : inputBits (k+b) + k + T + 1 ≤ I (k+b+T) + (k+b+T) + 1 := by
    have := li (k+b) (k+b+T) (by omega)
    omega
  refine ⟨_, hz.add (Heights.comp_poly hf' hz), ?_, ?_⟩
  · exact fun k b T ↦ (base k b T).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  intro k b T
  refine (lf _ (z (k+b+T)) ?_).trans (Nat.le_add_left ..)
  rw [Nat.add_assoc _ (budget B k) (A k)]
  exact Nat.add_le_add (base k b T) (ld k (k+b+T) (by omega))

/-- Audit the repaired policy with the original table bound at every call. The fixed
chronological branch and label repair are checked on arbitrary inputs and scratch. -/
theorem cleanPolicy_audit {c : Stmt} {B A : ℕ → ℕ} {d : ℕ}
    (large : Large c B) (hB : RAM.Poly B) (hA : RAM.Poly A)
    (checks : GoodChecks (fun k ↦ Heights.tables (A k)) c B)
    (regular : Regular (command c)) (depth : ∀ k, 1 ≤ k → budget B k < (k+1)^d)
    (ho : ∀ L u m, ordered.checks (Heights.tables L) u m)
    (hr : ∀ L u m, ArrayFinalLabels.cmd.checks (Heights.tables L) u m) :
    ∃ height, RAM.Poly height ∧
      (∀ k b T, inputBits (k+b) + k + T + 1 ≤ height (k+b+T)) ∧
      ∀ k T (p : Ports k T) b q
        (g : BitGrid.Grid p q (inputBits (k+b)) T (height (k+b+T))),
        1 ≤ k → (k+1)^29 ≤ T → ∀ {X : Type} [MetricSpace X] [Finite X] (v : Fin k → X),
          Function.Surjective v → BitAudit.PolicyOK g.spec v (cleanPolicy c d) 29 40 := by
  obtain ⟨f, hf, audit⟩ := regular.cleaned_audit
  obtain ⟨height, poly, width, fit⟩ := common_height hf hB hA
  refine ⟨height, poly, width, ?_⟩
  intro k T p b q g hk ht X _ _ v hv r pos C e hm n x hn s hi
  let _ := Fintype.ofFinite X
  let Y := Point (Fin k) C
  let _ : Fintype Y := Fintype.ofFinite _
  have hs : Function.Surjective (supply v C) := by
    intro y
    obtain ⟨i, he⟩ := hv y.point
    exact ⟨⟨i, by rw [he]; exact y.inside⟩, Cell.ext_point he⟩
  have size : Fintype.card (Index v C) ≤ k := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ label r.val (v i) = C))
  have hu : 0 < r.val / (k : ℝ) := div_pos pos (by positivity)
  have hd (y z : Y) (hne : y ≠ z) :
      1 ≤ dist y z / (r.val / k) ∧ dist y z / (r.val / k) ≤ (k : ℝ)^2 := by
    rw [le_div_iff₀ hu, one_mul, div_le_iff₀ hu]
    simpa only [Fintype.card_fin] using aspect (Fintype.card_le_of_surjective v hv) pos y z hne
  let _ : MetricSpace Y := rescaled Y hu
  have localIn : LocalInput (X := Y) (supply v C) e.toEquiv k p.tape x s :=
    ⟨hi.toReady, hi.scratch, hi.copies, hi.rows, hi.pointers, hi.requests, hi.metric⟩
  refine audit k T p q _ T _ g s (budget B) d (A k) 8 (layout localIn hn size)
    hi.scratch hi.size (hi.rows.le.trans (hn.trans size)) hk (depth k hk) ?_ ?_ (fit k b T)
  · exact final_safety (X := Y) large hk ht _ hs hm size hd e.toEquiv p x hn s localIn
  exact final_checks (X := Y) _ checks hk ht _ hs hm size hd e.toEquiv p x hn s localIn
    (ho _ _) (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) (hr _ _)

end OnlineMetricMatching.PathAllocation.ArrayPolicy
