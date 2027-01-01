module

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksGeometry

/-!
# Paying for expired registrations

A block of length w reserves w for each dyadic expiration threshold already crossed.
At a new crossing the predecessor's entire old length is fresh reserve, even if the
attached block had already crossed the same threshold.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

/-- Amount held at one expiration threshold. -/
def reserve (w : ℝ) (l : Fin (D + 1)) : ℝ := if 8 * 2 ^ l.val ≤ w then w else 0

/-- The potential of a block, apart from its current live registration. -/
def bank (D : ℕ) (w : ℝ) : ℝ := ∑ l : Fin (D + 1), reserve w l

/-- Surviving live credit after the block reaches w. -/
def survive (c w : ℝ) : ℝ := if w < 8 * c then c else 0

theorem bank_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ bank D w := by
  apply sum_nonneg
  intro l _
  unfold reserve
  split <;> first | exact hw | exact le_rfl

theorem bank_le {w : ℝ} (hw : 0 ≤ w) : bank D w ≤ (D + 1 : ℝ) * w := by
  have h (l : Fin (D + 1)) : reserve w l ≤ w := by
    unfold reserve
    split <;> first | exact hw | exact le_rfl
  exact (sum_le_sum (s := univ) (fun l _ ↦ h l)).trans_eq (by simp)

private theorem paid {u v w c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v ≤ w)
    (hc : c = 0 ∨ ∃ l : Fin (D + 1), c = 2 ^ l.val ∧ c ≤ u ∧ u < 8 * c) :
    c + bank D u + bank D v ≤ survive c w + bank D w := by
  let gain (l : Fin (D + 1)) := reserve w l - reserve u l - reserve v l
  have hg (l : Fin (D + 1)) : 0 ≤ gain l := by
    unfold gain reserve
    split_ifs <;> linarith
  have total : (∑ l, gain l) = bank D w - bank D u - bank D v := by
    simp [gain, bank, sum_sub_distrib]
  have pos := sum_nonneg (s := univ) (fun l _ ↦ hg l)
  unfold survive
  split
  · linarith
  · rename_i h
    rcases hc with e | ⟨l, e, he, hlt⟩
    · linarith
    have enough : c ≤ gain l := by
      unfold gain reserve
      rw [← e, ite_eq_left (le_of_not_gt h), ite_eq_right hlt.not_ge]
      split <;> linarith
    have sub := single_le_sum (fun p _ ↦ hg p) (mem_univ l)
    linarith

/-- A live credit either vanishes or certifies the currently valid length interval. -/
def ValidCredit (D : ℕ) (w c : ℝ) : Prop :=
  c = 0 ∨ ∃ l : Fin (D + 1), c = 2 ^ l.val ∧ c ≤ w ∧ w < 8 * c

theorem ValidCredit.same {w c : ℝ} (h : ValidCredit D w c) : survive c w = c := by
  rcases h with e | ⟨_, _, _, h⟩
  · simp [e, survive]
  · exact ite_eq_left h

theorem ValidCredit.le {w c : ℝ} (h : ValidCredit D w c) (hw : 0 ≤ w) : c ≤ w := by
  rcases h with e | ⟨_, _, h, _⟩
  · exact e.le.trans hw
  · exact h

/-- Splicing at an unregistered start cannot decrease live credit plus reserves. -/
theorem Move.payment {g f : Layout n} {a c : Fin n → ℝ} {i : Fin n} (h : Move a i g f)
    (ha : 0 ≤ a i) (hw : ∀ q, 0 ≤ g.w q) (hi : c i = 0)
    (hc : ∀ q, ValidCredit D (g.w q) (c q)) :
    (∑ q, (c q + bank D (g.w q))) ≤
      ∑ q, (survive (c q) (f.w q) + bank D (f.w q)) := by
  rcases h.form with e | ⟨r, ne, rfl⟩
  · rw [e]
    exact sum_le_sum fun q _ ↦ le_of_eq (by rw [(hc q).same])
  have eq := sum_pair (f := fun q ↦ c q + bank D (g.w q))
    (f' := fun q ↦ survive (c q) ((splice g a i r).w q) + bank D ((splice g a i r).w q))
    ne (fun q qi qr ↦ by simp [splice, qi, qr, (hc q).same])
  have hp := paid (hw r) (hw i)
    (show g.w r + g.w i ≤ g.w r + a i + g.w i by linarith) (hc r)
  rw [eq]
  simp only [splice, hi, ite_true, ite_eq_right ne.symm, show survive 0 0 = 0 by simp [survive]]
  linarith [bank_nonneg (D := D) (le_refl (0 : ℝ))]

/-- Each level and the live credit cost at most one copy of the total length. -/
theorem payment_le {w c : Fin n → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hc : ∀ q, ValidCredit D (w q) (c q)) :
    (∑ q, (c q + bank D (w q))) ≤ (D + 2 : ℝ) * ∑ q, w q := by
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  linarith [(hc q).le (hw q), bank_le (D := D) (hw q)]

end OnlineMetricMatching.PathAllocation.OfflineMarks
