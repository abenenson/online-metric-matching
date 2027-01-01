module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# First-fit spending at a single scale

`MarkScan.batch` starts with the arriving row and takes eligible earlier rows in increasing
order up to the first threshold crossing. A failed scan spends nothing. The cumulative set
`spent` suffices as state. The batch at time `t` depends only on entries through `t`.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.MarkScan

open Finset

variable {X : Type} [MetricSpace X] (x : ℕ → X) (a : ℕ → ℝ) (r d : ℝ)

/-- The current row and the first `p` indices, restricted to available small neighbors. -/
def trial (s : Finset ℕ) (t p : ℕ) : Finset ℕ :=
  insert t ((range p).filter fun i ↦ i ∉ s ∧ 0 < a i ∧ a i < d ∧ dist (x i) (x t) ≤ r)

/-- Successful stopping positions among the `t+1` possible cuts. -/
def cuts (s : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (range (t + 1)).filter fun p ↦ d ≤ ∑ i ∈ trial x a r d s t p, a i

/-- Commit the first successful trial only on a small positive arrival. -/
def takeRows (s : Finset ℕ) (t : ℕ) : Finset ℕ :=
  if h : (0 < a t ∧ a t < d) ∧ (cuts x a r d s t).Nonempty then
    trial x a r d s t ((cuts x a r d s t).min' h.2)
  else ∅

/-- Rows consumed strictly before time `t`. -/
def spent : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 =>
    let s := spent t
    s ∪ takeRows x a r d s t

/-- Empty on failure, otherwise the entire set spent by this mark. -/
def batch (t : ℕ) : Finset ℕ := takeRows x a r d (spent x a r d t) t

theorem spent_succ (t : ℕ) :
    spent x a r d (t + 1) = spent x a r d t ∪ batch x a r d t := by
  rw [spent, batch]

private theorem trial_mem {s : Finset ℕ} {t p i : ℕ} (hp : p ≤ t)
    (hi : i ∈ trial x a r d s t p) :
    i = t ∨ i < t ∧ i ∉ s ∧ 0 < a i ∧ a i < d ∧ dist (x i) (x t) ≤ r := by
  simp only [trial, mem_insert, mem_filter, mem_range] at hi
  exact hi.imp_right fun h ↦ ⟨lt_of_lt_of_le h.1 hp, h.2⟩

theorem member {t i : ℕ} (hr : 0 ≤ r) (hi : i ∈ batch x a r d t) :
    t ∈ batch x a r d t ∧ 0 < a i ∧ a i < d ∧ dist (x i) (x t) ≤ r ∧
      (i = t ∨ i < t ∧ i ∉ spent x a r d t) := by
  unfold batch takeRows at *
  split at hi
  · rename_i h
    rw [dite_eq_left h]
    refine ⟨mem_insert_self .., ?_⟩
    have hp := (mem_filter.mp (min'_mem _ h.2)).1
    rcases trial_mem x a r d (Nat.le_of_lt_succ (mem_range.mp hp)) hi with e | g
    · subst i
      exact ⟨h.1.1, h.1.2, by simpa using hr, Or.inl rfl⟩
    · exact ⟨g.2.2.1, g.2.2.2.1, g.2.2.2.2, Or.inr ⟨g.1, g.2.1⟩⟩
  · simp at hi

theorem mem_spent {i t : ℕ} :
    i ∈ spent x a r d t ↔ ∃ j < t, i ∈ batch x a r d j := by
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    rw [spent_succ, mem_union, ih]
    exact ⟨fun h ↦ h.elim (fun ⟨j, hj, e⟩ ↦ ⟨j, by omega, e⟩) (fun e ↦ ⟨t, by omega, e⟩),
      fun ⟨j, hj, e⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
        (fun h ↦ Or.inl ⟨j, h, e⟩) (fun h ↦ Or.inr (h ▸ e))⟩

private theorem trial_upper (ha : ∀ i, 0 ≤ a i) {s : Finset ℕ} {t : ℕ} (ht : a t < d)
    (h : (cuts x a r d s t).Nonempty) :
    (∑ i ∈ trial x a r d s t ((cuts x a r d s t).min' h), a i) < 2 * d := by
  have hm := mem_filter.mp (min'_mem _ h)
  generalize he : (cuts x a r d s t).min' h = q at hm ⊢
  cases q with
  | zero =>
    simp only [trial, range_zero, filter_empty, insert_empty_eq, sum_singleton] at hm
    exact (ht.not_ge hm.2).elim
  | succ p =>
    have prev : (∑ i ∈ trial x a r d s t p, a i) < d := by
      by_contra! bad
      have hp := mem_range.mp hm.1
      have le := min'_le _ p (mem_filter.mpr ⟨mem_range.mpr (by omega), bad⟩ :
        p ∈ cuts x a r d s t)
      exact (Nat.not_succ_le_self p) (le_trans he.ge le)
    by_cases e : p ∉ s ∧ 0 < a p ∧ a p < d ∧ dist (x p) (x t) ≤ r
    · have sub : trial x a r d s t (p + 1) ⊆ insert p (trial x a r d s t p) := by
        intro i hi
        simp only [trial, range_add_one, mem_insert, mem_filter] at hi ⊢
        grind
      have hp := mem_range.mp hm.1
      have hn : p ∉ trial x a r d s t p := by
        simp [trial, show p ≠ t by omega]
      apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ ha i))
      rw [sum_insert hn]
      linarith [e.2.2.1]
    · have eq : trial x a r d s t (p + 1) = trial x a r d s t p := by
        simp [trial, range_add_one, filter_insert, e]
      rw [eq]
      linarith [ha t]

theorem mass (ha : ∀ i, 0 ≤ a i) {t : ℕ} (ht : t ∈ batch x a r d t) :
    d ≤ ∑ i ∈ batch x a r d t, a i ∧ (∑ i ∈ batch x a r d t, a i) < 2 * d := by
  unfold batch takeRows at *
  split at ht
  · rename_i h
    rw [dite_eq_left h]
    exact ⟨(mem_filter.mp (min'_mem _ h.2)).2, trial_upper x a r d ha h.1.2 h.2⟩
  · simp at ht

theorem missed {t : ℕ} (ht : 0 < a t ∧ a t < d) (hn : t ∉ batch x a r d t) :
    (∑ i ∈ trial x a r d (spent x a r d t) t t, a i) < d := by
  by_contra! h
  have hc : (cuts x a r d (spent x a r d t) t).Nonempty :=
    ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩⟩
  apply hn
  unfold batch takeRows
  rw [dite_eq_left ⟨ht, hc⟩]
  exact mem_insert_self ..

private theorem takeRows_congr {y : ℕ → X} {b : ℕ → ℝ} {t : ℕ}
    (hx : ∀ i ≤ t, x i = y i) (ha : ∀ i ≤ t, a i = b i) (s : Finset ℕ) :
    takeRows x a r d s t = takeRows y b r d s t := by
  have ht : ∀ p ≤ t, trial x a r d s t p = trial y b r d s t p := by
    intro p hp
    unfold trial
    congr 1
    apply filter_congr
    intro i hi
    have hit := (mem_range.mp hi).le.trans hp
    rw [ha i hit, hx i hit, hx t le_rfl]
  have hc : cuts x a r d s t = cuts y b r d s t := by
    apply filter_congr
    intro p hp
    have hpt := Nat.le_of_lt_succ (mem_range.mp hp)
    have eq : (∑ i ∈ trial x a r d s t p, a i) = ∑ i ∈ trial y b r d s t p, b i := by
      rw [← ht p hpt]
      apply sum_congr rfl
      intro i hi
      rcases trial_mem x a r d hpt hi with h | h
      · exact ha i h.le
      · exact ha i h.1.le
    rw [eq]
  unfold takeRows
  simp only [hc, ha t le_rfl]
  split
  · rename_i h
    exact ht _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem _ h.2)).1))
  · rfl

/-- Equal prefixes, even with different continuations, produce identical spending decisions. -/
theorem batch_congr {y : ℕ → X} {b : ℕ → ℝ} {t : ℕ}
    (hx : ∀ i ≤ t, x i = y i) (ha : ∀ i ≤ t, a i = b i) :
    batch x a r d t = batch y b r d t := by
  have aux : ∀ p ≤ t, spent x a r d p = spent y b r d p := by
    intro p
    induction p with
    | zero => intro; rfl
    | succ p ih =>
      intro hp
      rw [spent, spent]
      rw [ih (by omega), takeRows_congr x a r d (y := y) (b := b)
        (fun i hi ↦ hx i (by omega)) (fun i hi ↦ ha i (by omega))]
  unfold batch
  rw [aux t le_rfl, takeRows_congr x a r d hx ha]

end OnlineMetricMatching.PathAllocation.MarkScan
