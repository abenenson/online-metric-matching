module

public import OnlineMetricMatching.PathAllocation.Transfer.Reduction

/-!
# Local service in the supplied label order

`repair` simulates a rule, translating virtual labels by a permutation.
At every arrival the first free virtual label with a local partner is used
to redirect the service. Only this scan, the swap and the virtual rule enter
the computation. Offline assignments enter the cost proof alone.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TapePolicy

open Finset Function
open scoped Classical

variable {X S : Type} [Fintype S] {n : ℕ} (v : S → X)
  (f : S ≃ Fin (Fintype.card S))

/-- Candidate indices in scan order. The free set is in virtual labels. -/
def eligible (y : X) (a : Fin n → S) (e : Equiv.Perm S) :=
  univ.filter (fun t ↦ f.symm t ∈ free a ∧ y = v (e (f.symm t)))

/-- First eligible virtual label. -/
def first (y : X) (a : Fin n → S) (e : Equiv.Perm S)
    (h : (eligible v f y a e).Nonempty) : S :=
  f.symm ((eligible v f y a e).min' h)

theorem first_spec (y : X) (a : Fin n → S) (e : Equiv.Perm S)
    (h : (eligible v f y a e).Nonempty) :
    let j := first v f y a e h
    j ∈ free a ∧ y = v (e j) ∧ ∀ t ∈ free a, y = v (e t) → f j ≤ f t := by
  obtain ⟨hj, hy⟩ := (mem_filter.mp ((eligible v f y a e).min'_mem h)).2
  refine ⟨hj, hy, fun t ht he ↦ ?_⟩
  rw [first, f.apply_symm_apply]
  exact min'_le _ _ (by simp [eligible, ht, he])

/-- Exchange partners before applying the permutation to the virtual choice i.
If no local partner is available, retain the existing permutation. -/
def step (y : X) (a : Fin n → S) (i : S) (e : Equiv.Perm S) : Equiv.Perm S :=
  if h : (eligible v f y a e).Nonempty then
    (Equiv.swap i (first v f y a e h)).trans e
  else e

theorem step_past (y : X) (a : Fin n → S) (i : S) (e : Equiv.Perm S)
    (hi : i ∉ used a) (r : Fin n) : step v f y a i e (a r) = e (a r) := by
  unfold step
  split
  · rename_i h
    have hj := (first_spec v f y a e h).1
    have h₁ : a r ≠ i := fun t ↦ hi (mem_used.mpr ⟨r, t⟩)
    have h₂ : a r ≠ first v f y a e h := fun t ↦ mem_free.mp hj (mem_used.mpr ⟨r, t⟩)
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · rfl

variable (p : Rule X S)

/-- Start at the identity. Each extension updates the pairing from the entire
older virtual prefix and its next label. -/
def pairing : {n : ℕ} → (Fin n → X) → n ≤ Fintype.card S → Equiv.Perm S
  | 0, _, _ => Equiv.refl S
  | _ + 1, z, h =>
    step v f (z 0) (p.run (Fin.tail z) (Nat.le_of_succ_le h))
      (p.run z h 0) (pairing (Fin.tail z) (Nat.le_of_succ_le h))

theorem pairing_zero (x : Fin 0 → X) (h : 0 ≤ Fintype.card S) :
    pairing v f p x h = Equiv.refl S := rfl

theorem pairing_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    pairing v f p (push y x) h =
      step v f y (p.run x (Nat.le_of_succ_le h)) (p.run (push y x) h 0)
        (pairing v f p x (Nat.le_of_succ_le h)) := by
  rw [pairing]
  simp [push]

/-- Physical output is the new partner of the virtual choice. -/
def repair : Rule X S where
  run x h := pairing v f p x h ∘ p.run x h
  legal x h := (pairing v f p x h).injective.comp (p.legal x h)
  past x y h := by
    funext r
    rw [pairing_push]
    change step v f y (p.run x _) (p.run (push y x) h 0) (pairing v f p x _)
      (Fin.tail (p.run (push y x) h) r) = _
    rw [p.past]
    exact step_past v f y _ _ _ (LocalService.fresh p x y h) r

theorem repair_zero (x : Fin 0 → X) (h : 0 ≤ Fintype.card S) :
    (repair v f p).run x h = Fin.elim0 := funext fun i ↦ Fin.elim0 i

/-- Chronological output recurrence, including the unchanged earlier answers. -/
theorem repair_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    let ht := Nat.le_of_succ_le h
    let i := p.run (push y x) h 0
    (repair v f p).run (push y x) h =
      push (step v f y (p.run x ht) i (pairing v f p x ht) i) ((repair v f p).run x ht) := by
  rw [LocalService.run_push (repair v f p) x y h]
  simp only [repair, comp_apply, pairing_push]

variable [MetricSpace X]

private lemma step_cost (y : X) (a : Fin n → S) (i : S) (e : Equiv.Perm S)
    (hi : i ∉ used a) :
    let g := step v f y a i e
    dist y (v (g i)) + potential v (push i a) g ≤ dist y (v i) + potential v a e ∧
    ((∃ j ∈ free a, y = v (e j)) → y = v (g i)) := by
  dsimp only [step]
  split
  · rename_i h
    have hy := (first_spec v f y a e h).2.1
    rw [Equiv.trans_apply, Equiv.swap_apply_left, ← hy, dist_self, zero_add,
      dist_comm, add_comm (dist (v i) y)]
    exact ⟨by simpa only [← hy] using splice v a e hi (first v f y a e h), fun _ ↦ rfl⟩
  · rename_i h
    refine ⟨by linarith [potential_push v a e hi, dist_triangle y (v i) (v (e i))], ?_⟩
    rintro ⟨j, hj, hy⟩
    exact (h ⟨f j, by simp [eligible, hj, hy]⟩).elim

private lemma local_invariant (x : Fin n → X) (h : n ≤ Fintype.card S) :
    cost v x ((repair v f p).run x h) + potential v (p.run x h) (pairing v f p x h) ≤
      cost v x (p.run x h) ∧
    (opt v x = 0 → cost v x ((repair v f p).run x h) = 0) := by
  induction x using Fin.consInduction with
  | elim0 => simp [cost, pairing, potential]
  | cons y x ih =>
    have ht := Nat.le_of_succ_le h
    obtain ⟨hc, hz⟩ := ih ht
    have hs := step_cost v f y _ _ (pairing v f p x ht) (LocalService.fresh p x y h)
    rw [tail_cost, (repair v f p).past]
    have head : (repair v f p).run (push y x) h 0 =
        pairing v f p (push y x) h (p.run (push y x) h 0) := rfl
    rw [head, pairing_push]
    constructor
    · rw [tail_cost, p.past]
      conv_lhs =>
        rhs
        rw [LocalService.run_push p x y h]
      linarith! [hs.1]
    · intro he
      have h0 := hz (le_antisymm ((opt_mono x y h).trans he.le) (opt_nonneg ht))
      have hy := hs.2 (LocalService.available v x y h _ _ (p.legal x ht) h0 he)
      rw [← hy, dist_self, h0, add_zero]

/-- Changing to local service whenever possible costs nothing extra,
even on a prefix, for each deterministic draw. -/
theorem repair_cost_le (x : Fin n → X) (h : n ≤ Fintype.card S) :
    cost v x ((repair v f p).run x h) ≤ cost v x (p.run x h) :=
  (le_add_of_nonneg_right (potential_nonneg v _ _)).trans (local_invariant v f p x h).1

/-- Every draw has zero cost on every zero-optimum history. -/
theorem repair_cost_zero (x : Fin n → X) (h : n ≤ Fintype.card S) (hz : opt v x = 0) :
    cost v x ((repair v f p).run x h) = 0 :=
  (local_invariant v f p x h).2 hz

/-- A bound only on positive full inputs suffices. Padding uses unused optimal
labels in the proof and never changes the online history. -/
theorem competitive_repair {q : Algorithm X S} {R : ℝ} (hq : FullPositive v q R) :
    Competitive v (q.map (repair v f)) R :=
  hq.competitive_map (repair v f) (fun r {_} x h ↦ repair_cost_le v f r x h)
    (fun r {_} x h ↦ repair_cost_zero v f r x h)

/-- Virtual service in chronological order by the supplied numbering. -/
def chronological (X : Type) (f : S ≃ Fin (Fintype.card S)) : Rule X S where
  run _ h i := f.symm (i.rev.castLE h)
  legal _ _ := f.symm.injective.comp ((Fin.castLE_injective _).comp Fin.rev_injective)
  past _ _ _ := by
    funext i
    apply congrArg f.symm
    apply Fin.ext
    simp [Fin.rev_succ]

omit [MetricSpace X] in
theorem chronological_next (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    (chronological X f).run (push y x) h 0 = f.symm ⟨n, h⟩ := by
  apply congrArg f.symm
  apply Fin.ext
  simp [Fin.rev]

end OnlineMetricMatching.PathAllocation.TapePolicy
