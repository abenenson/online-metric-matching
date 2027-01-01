module

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksPotential

/-!
# Live registrations and permanent scores

A nonzero credit stores a live registration. Its value equals the current score
of the recipient. Raising one score cancels at most that recipient's old credit.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

/-- Registration and removal records. Each row needs just one level slot because
it can only be removed after its registration has ceased to be live. -/
structure Book (n D : ℕ) where
  g : Layout n
  c : Fin n → ℝ
  s : Fin n → ℝ
  j : Fin n → Fin n
  l : Fin n → Fin (D + 1)

/-- Evidence retained for a removed row. -/
def Charged (a : Fin n → ℝ) (K : ℝ) (B : Fin (D + 1) → Fin n → Finset (Fin n))
    (s : Fin n → ℝ) (i : Fin n) (l : Fin (D + 1)) : Prop :=
  0 < a i → a i ≤ K⁻¹ ^ 10 * s i ∨
    (a i < K⁻¹ ^ 10 * 2 ^ l.val ∧ ∀ j, i ∈ B l j → 2 ^ l.val < 4 * s j)

/-- History needed for future steps. The history field distinguishes a past
self-registration from a mark made available to another block. -/
structure Valid (x y : Fin n → X) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (K : ℝ) (B : Fin (D + 1) → Fin n → Finset (Fin n)) (z : Book n D) : Prop where
  geom : Sound x y a π z.g
  live : ∀ q, z.c q ≠ 0 →
    q ∈ z.g.U ∧ z.c q = 2 ^ (z.l q).val ∧ z.c q ≤ z.g.w q ∧ z.g.w q < 8 * z.c q ∧
    z.s (z.j q) = z.c q ∧ markEligible x a K B (z.l q) q (z.j q)
  inj : ∀ u v, z.c u ≠ 0 → z.c v ≠ 0 → z.j u = z.j v → u = v
  score : ∀ q, 0 ≤ z.s q
  pay : (∑ q, z.s q) ≤ ∑ q, (z.c q + bank D (z.g.w q))
  history : ∀ q ∈ z.g.U, a q ≤ K⁻¹ ^ 10 * z.s q ∨ 8 * z.s q ≤ z.g.w q ∨
    (z.c q ≠ 0 ∧ z.j q = q)
  removed : ∀ q ∉ z.g.U, 2 ^ (z.l q).val ≤ z.g.w (z.g.b q) ∧ Charged a K B z.s q (z.l q)

variable {x y : Fin n → X} {a : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
variable {K : ℝ} {B : Fin (D + 1) → Fin n → Finset (Fin n)}
  {z : Book n D} {i j : Fin n} {l : Fin (D + 1)}

theorem Valid.credit (h : Valid x y a π K B z) (q : Fin n) :
    ValidCredit D (z.g.w q) (z.c q) := by
  by_cases e : z.c q = 0
  · exact Or.inl e
  obtain ⟨_, v, lo, hi, _⟩ := h.live q e
  exact Or.inr ⟨z.l q, v, lo, hi⟩

theorem Charged.mono {s s' : Fin n → ℝ} (h : Charged a K B s i l) (hs : ∀ q, s q ≤ s' q) :
    Charged a K B s' i l := by
  intro hi
  rcases h hi with u | ⟨u, v⟩
  · exact Or.inl (u.trans (mul_le_mul_of_nonneg_left (hs i) (by positivity)))
  · exact Or.inr ⟨u, fun q hq ↦ (v q hq).trans_le
      (mul_le_mul_of_nonneg_left (hs q) (by norm_num))⟩

/-- Reassign j to i and erase the credit of any displaced start. -/
def register (z : Book n D) (i j : Fin n) (l : Fin (D + 1)) : Book n D where
  g := z.g
  c q := if q = i then 2 ^ l.val else if z.j q = j then 0 else z.c q
  s q := if q = j then 2 ^ l.val else z.s q
  j q := if q = i then j else z.j q
  l q := if q = i then l else z.l q

private theorem loss_le (h : Valid x y a π K B z) (j : Fin n) :
    (∑ q, if z.j q = j then z.c q else 0) ≤ z.s j := by
  by_cases e : ∃ q, z.c q ≠ 0 ∧ z.j q = j
  · obtain ⟨q, cq, rfl⟩ := e
    rw [sum_eq_single_of_mem q (mem_univ _)]
    · simp [(h.live q cq).2.2.2.2.1]
    intro p _ ne
    split
    · exact Classical.byContradiction fun cp ↦ ne (h.inj p q cp cq ‹_›)
    · rfl
  rw [sum_eq_zero]
  · exact h.score j
  intro p _
  split
  · exact Classical.byContradiction fun cp ↦ e ⟨p, cp, ‹_›⟩
  · rfl

private theorem register_pay (h : Valid x y a π K B z) (ci : z.c i = 0)
    (j : Fin n) (l : Fin (D + 1)) :
    (∑ q, (register z i j l).s q) ≤
      ∑ q, ((register z i j l).c q + bank D (z.g.w q)) := by
  have se (q) : (register z i j l).s q = z.s q +
      (if q = j then 2 ^ l.val - z.s j else 0) := by
    by_cases e : q = j <;> simp [register, e]
  have ce (q) : (register z i j l).c q + bank D (z.g.w q) =
      (z.c q + bank D (z.g.w q)) + (if q = i then 2 ^ l.val else 0) -
        (if z.j q = j then z.c q else 0) := by
    by_cases e : q = i
    · simp [register, e, ci, add_comm]
    by_cases u : z.j q = j <;> simp [register, e, u]
  rw [sum_congr rfl (fun q _ ↦ se q), sum_congr rfl (fun q _ ↦ ce q),
    sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  linarith [h.pay, loss_le h j]

/-- A successful registration preserves the budget and all past removal evidence. -/
theorem Valid.after_register {R : Fin n → ℝ} (marks : OnlineMarks x a k K D B R)
    (h : Valid x y a π K B z) (hi : i ∈ z.g.U) (ci : z.c i = 0)
    (lo : 2 ^ l.val ≤ z.g.w i) (up : z.g.w i < 2 * 2 ^ l.val)
    (he : markEligible x a K B l i j) (cheap : 4 * z.s j ≤ 2 ^ l.val) :
    Valid x y a π K B (register z i j l) := by
  have pos : (0 : ℝ) < 2 ^ l.val := by positivity
  have mono (q) : z.s q ≤ (register z i j l).s q := by
    simp only [register]
    split
    · subst q; linarith
    · exact le_rfl
  have old {q} (hq : q ≠ i) (c : (register z i j l).c q ≠ 0) :
      z.j q ≠ j ∧ z.c q ≠ 0 := by
    simp only [register, ite_eq_right hq] at c
    split at c
    · contradiction
    · exact ⟨‹_›, c⟩
  refine ⟨h.geom, ?_, ?_, fun q ↦ (h.score q).trans (mono q), register_pay h ci j l, ?_, ?_⟩
  · intro q c
    by_cases e : q = i
    · subst q
      simpa [register] using And.intro hi (And.intro lo
        (And.intro (show z.g.w i < 8 * 2 ^ l.val by linarith) he))
    obtain ⟨ne, cc⟩ := old e c
    simpa [register, e, ne] using h.live q cc
  · intro u v cu cv eq
    by_cases ui : u = i
    · by_cases vi : v = i
      · exact ui.trans vi.symm
      exact ((old vi cv).1 (by simpa [register, ui, vi] using eq.symm)).elim
    by_cases vi : v = i
    · exact ((old ui cu).1 (by simpa [register, ui, vi] using eq)).elim
    exact h.inj u v (old ui cu).2 (old vi cv).2 (by simpa [register, ui, vi] using eq)
  · intro q hq
    by_cases qj : q = j
    · subst q
      by_cases ji : j = i
      · right; right
        simp [register, ji, pos.ne']
      left
      unfold markEligible at he
      split at he
      · contradiction
      · have small := he.1
        have hs : a j < K⁻¹ ^ 10 * 2 ^ l.val := by
          exact (marks.level l).small small |>.2
        simpa [register] using hs.le
    rcases h.history q hq with u | v | ⟨c, e⟩
    · exact Or.inl (by simpa [register, qj] using u)
    · exact Or.inr (Or.inl (by simpa [register, qj] using v))
    · have qi : q ≠ i := by rintro rfl; contradiction
      exact Or.inr (Or.inr (by simp [register, qi, e, qj, c]))
  · intro q hq
    obtain ⟨len, ch⟩ := h.removed q hq
    have qi : q ≠ i := fun e ↦ hq (e.symm ▸ hi)
    change 2 ^ ((register z i j l).l q).val ≤ z.g.w (z.g.b q) ∧ _
    rw [show (register z i j l).l q = z.l q by simp [register, qi]]
    exact ⟨len, ch.mono mono⟩

/-- Pairs of resources and levels that the permanent score has yet to reach. -/
def remaining (z : Book n D) : Finset (Fin n × Fin (D + 1)) :=
  univ.filter fun p ↦ z.s p.1 < 2 ^ p.2.val

theorem register_decreases (i : Fin n) (cheap : 4 * z.s j ≤ 2 ^ l.val) :
    (remaining (register z i j l)).card < (remaining z).card := by
  have pos : (0 : ℝ) < 2 ^ l.val := by positivity
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨u, e⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨u, ?_⟩
    simp only [register] at e
    split at e
    · rename_i eq
      rw [eq]
      linarith
    · exact e
  · intro sub
    have h := sub (show (j, l) ∈ remaining z from
      mem_filter.mpr ⟨mem_univ _, show z.s j < 2 ^ l.val by linarith⟩)
    have bad : (register z i j l).s j < 2 ^ l.val := (mem_filter.mp h).2
    simp [register] at bad

/-- No initial scores or registrations. -/
def blank (D : ℕ) (x y : Fin n → X) (π : Equiv.Perm (Fin n)) : Book n D :=
  ⟨initial x y π, fun _ ↦ 0, fun _ ↦ 0, id, fun _ ↦ 0⟩

theorem blank_valid (lo : ∀ u v : X, u ≠ v → 1 ≤ dist u v) :
    Valid x y a π K B (blank D x y π) := by
  have g : Sound x y a π (initial x y π) := initial_sound lo
  refine ⟨g, by simp [blank], by simp [blank], fun _ ↦ le_rfl, ?_, ?_,
    by simp [blank, initial]⟩
  · simp only [blank, sum_const_zero, zero_add]
    exact sum_nonneg fun q _ ↦ bank_nonneg (g.nonneg q)
  · intro q _
    exact Or.inr (Or.inl (by simpa [blank] using g.nonneg q))

end OnlineMetricMatching.PathAllocation.OfflineMarks
