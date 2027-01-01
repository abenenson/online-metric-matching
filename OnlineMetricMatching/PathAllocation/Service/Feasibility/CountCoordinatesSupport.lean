module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.MatrixRepair
public import OnlineMetricMatching.PathAllocation.Laws.SeparateLaws
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret

/-!
# Possible count coordinates

Only counts compatible with both capacities index a block. The bounds
for upper tails and their complements apply at every natural threshold,
even when the list of thresholds extends beyond the capacity.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Fintype R] {cap : X → ℕ} {v : X → Prop} {t : ℕ}

/-- Fill the cell first, then the outside. -/
theorem CountIndex.nonempty (v : X → Prop) (h : t ≤ ∑ x, cap x) :
    Nonempty (CountIndex cap v t) := by
  have ht : cellCap cap v + cellCap cap (fun x ↦ ¬v x) = ∑ x, cap x := by
    unfold cellCap
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : v x <;> simp [hx]
  refine ⟨⟨⟨cellCap cap v - t, by omega⟩, ?_⟩⟩
  unfold PossibleCount
  dsimp
  omega

/-- One possible count per integer from zero through the cell capacity at most. -/
theorem CountIndex.card_le (cap : X → ℕ) (v : X → Prop) (t : ℕ) :
    Fintype.card (CountIndex cap v t) ≤ cellCap cap v + 1 := by
  simpa using Fintype.card_subtype_le (PossibleCount cap v t)

/-- Size of the joint simplex of one row. -/
theorem CountIndex.pair_card_le (cap : X → ℕ) (v : X → Prop) (t : ℕ) :
    Fintype.card (CountIndex cap v t × X) ≤ ((∑ x, cap x) + 1) * Fintype.card X := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right _ ((CountIndex.card_le cap v t).trans
    (Nat.add_le_add_right (cellCap_le cap v) 1))

/-- Every sample in a feasible law has a possible count, even a null sample. -/
theorem LocalLaw.possible (L : LocalLaw cap R) (v : X → Prop) (i : L.I) :
    PossibleCount cap v (Fintype.card R) (L.count v i) := by
  have fits (w : X → Prop) : #{r | w (L.A i r)} ≤ cellCap cap w := by
    have h := Nat.cast_nonneg (α := ℝ) (L.count w i).val
    rw [L.count_cast, remaining_eq] at h
    simp only [mark, sum_boole] at h
    exact_mod_cast sub_nonneg.mp h
  have split := card_filter_add_card_filter_not (s := univ) (fun r ↦ v (L.A i r))
  rw [card_univ] at split
  have a := fits v
  have b := fits (fun x ↦ ¬v x)
  simp only [PossibleCount,LocalLaw.count,Nat.sub_sub_self a]
  rw [← split, Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _, le_trans (le_of_eq (congrArg Finset.card ?_)) b⟩
  ext r
  simp

/-- Outside the simplex the count law vanishes. -/
theorem LocalLaw.impossible (L : LocalLaw cap R) (v : X → Prop) (b)
    (h : ¬PossibleCount cap v (Fintype.card R) b) : (L.countLaw v).p b = 0 := by
  change L.P.avg (fun i ↦ mark (L.count v i = b)) = 0
  have he (i : L.I) : L.count v i ≠ b := fun e ↦ h (e ▸ L.possible v i)
  simp [he, Law.const]

/-- The threshold event on a count block, with no padding variables. -/
def countTail (p : Law (CountIndex cap v t)) (k : ℕ) :=
  ∑ b, p.p b * mark (k < b.val.val)

theorem countTail_eq (p : Law (CountIndex cap v t)) (k : ℕ) :
    countTail p k = (extendCounts p).tail k := by
  unfold Law.tail Law.avg
  rw [sum_possible (t := t) _ (fun b h ↦ by simp [extendCounts,h])]
  exact sum_congr rfl fun b _ ↦ by simp [extendCounts,b.property]

theorem countTail_compl (p : Law (CountIndex cap v t)) (k : ℕ) :
    1 - countTail p k = ∑ b, p.p b * mark (b.val.val ≤ k) := by
  unfold countTail
  rw [← p.total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rcases lt_or_ge k b.val.val with h | h
  · simp [h,not_le.mpr h]
  simp [h,not_lt.mpr h]

/-- A witness carries at least its coordinate mass into the tail. -/
theorem countTail_lower (p : Law (CountIndex cap v t)) {k : ℕ}
    (b : CountIndex cap v t) (h : k < b.val.val) : p.p b ≤ countTail p k := by
  unfold countTail
  exact (show p.p b = p.p b * mark (k < b.val.val) by simp [h]).trans_le
    (single_le_sum (fun j _ ↦ mul_nonneg (p.nn j) (mark_nn (k < j.val.val))) (mem_univ b))

theorem countTail_compl_lower (p : Law (CountIndex cap v t)) {k : ℕ}
    (b : CountIndex cap v t) (h : b.val.val ≤ k) : p.p b ≤ 1 - countTail p k := by
  rw [countTail_compl]
  exact (show p.p b = p.p b * mark (b.val.val ≤ k) by simp [h]).trans_le
    (single_le_sum (fun j _ ↦ mul_nonneg (p.nn j) (mark_nn (j.val.val ≤ k))) (mem_univ b))

/-- Uniform initialization on exactly the possible counts. -/
def uniformCounts (cap : X → ℕ) (v : X → Prop) (t : ℕ) [Nonempty (CountIndex cap v t)] :
    Law (CountIndex cap v t) where
  p _ := 1 / (Fintype.card (CountIndex cap v t) : ℝ)
  nn _ := by positivity
  total := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)

/-- A common coordinate lower bound passes to either nonempty threshold event. -/
theorem countTail_floor (q : Law (CountIndex cap v t)) {ε : ℝ} (hl : ∀ b, ε ≤ q.p b)
    (k : ℕ) :
    ((∀ a : Law (CountIndex cap v t), countTail a k = 0) ∨ ε ≤ countTail q k) ∧
    ((∀ a : Law (CountIndex cap v t), 1 - countTail a k = 0) ∨ ε ≤ 1 - countTail q k) := by
  constructor
  · by_cases h : ∃ b : CountIndex cap v t, k < b.val.val
    · obtain ⟨b,hb⟩ := h
      exact Or.inr ((hl b).trans (countTail_lower q b hb))
    exact Or.inl fun _ ↦ sum_eq_zero fun b _ ↦ by simp [show ¬k < b.val.val from fun e ↦ h ⟨b,e⟩]
  by_cases h : ∃ b : CountIndex cap v t, b.val.val ≤ k
  · obtain ⟨b,hb⟩ := h
    exact Or.inr ((hl b).trans (countTail_compl_lower q b hb))
  left
  intro a
  rw [countTail_compl]
  exact sum_eq_zero fun b _ ↦ by simp [show ¬b.val.val ≤ k from fun e ↦ h ⟨b,e⟩]

/-- Each possible side of every threshold has a uniform lower bound.
An impossible side is zero under every law, including at padded indices. -/
theorem countTail_cases [Nonempty (CountIndex cap v t)] (k : ℕ) :
    let U := uniformCounts cap v t
    let ε := 1 / (Fintype.card (CountIndex cap v t) : ℝ)
    ((∀ p : Law (CountIndex cap v t), countTail p k = 0) ∨ ε ≤ countTail U k) ∧
    ((∀ p : Law (CountIndex cap v t), 1 - countTail p k = 0) ∨ ε ≤ 1 - countTail U k) :=
  countTail_floor (uniformCounts cap v t) (fun _ ↦ le_rfl) k

/-- Mixing toward the uniform distribution puts every nonempty side of
a threshold at least γ divided by the block size away from zero. -/
theorem countTail_mixed (p q : Law (CountIndex cap v t)) (γ : ℝ) (hγ : γ ≤ 1)
    (hm : ∀ b, q.p b = (1 - γ) * p.p b + γ * (1 / Fintype.card (CountIndex cap v t)))
    (k : ℕ) :
    let ε := γ / Fintype.card (CountIndex cap v t)
    ((∀ a : Law (CountIndex cap v t), countTail a k = 0) ∨ ε ≤ countTail q k) ∧
    ((∀ a : Law (CountIndex cap v t), 1 - countTail a k = 0) ∨ ε ≤ 1 - countTail q k) := by
  have hl (b) : γ / Fintype.card (CountIndex cap v t) ≤ q.p b := by
    rw [hm, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hγ) (p.nn b))
  exact countTail_floor q hl k

end OnlineMetricMatching.PathAllocation
