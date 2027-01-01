module

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksRegister

/-!
# Failed registration and removal of a start

A large auxiliary edge that cannot register has already earned a sufficiently
large score through a mark. A self-registration that expired would leave the
resource affordable. Smaller edges retain the failed tests of all spending owners.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

variable {x y : Fin n → X} {a : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
variable {K : ℝ} {B : Fin (D + 1) → Fin n → Finset (Fin n)}
  {z : Book n D} {i j : Fin n} {l : Fin (D + 1)}

/-- The tests that fail before removing an unregistered block. -/
def Blocked (x : Fin n → X) (a : Fin n → ℝ) (K : ℝ)
    (B : Fin (D + 1) → Fin n → Finset (Fin n)) (z : Book n D)
    (i : Fin n) (l : Fin (D + 1)) : Prop :=
  ∀ j, markEligible x a K B l i j → 2 ^ l.val < 4 * z.s j

theorem Valid.charge {R : Fin n → ℝ} (marks : OnlineMarks x a k K D B R)
    (h : Valid x y a π K B z) (hi : i ∈ z.g.U) (ci : z.c i = 0)
    (up : z.g.w i < 2 * 2 ^ l.val) (no : Blocked x a K B z i l) :
    Charged a K B z.s i l := by
  intro _
  rcases lt_or_ge (a i) (K⁻¹ ^ 10 * 2 ^ l.val) with small | big
  · exact Or.inr ⟨small, fun j hj ↦ no j (marks.spent_eligible hj)⟩
  have high := no i (by simp only [markEligible, ite_eq_left big])
  rcases h.history i hi with paid | expired | live
  · exact Or.inl paid
  · linarith
  · exact (live.1 ci).elim

/-- Keep permanent scores, expire any newly invalid registration, and store
the level of this removal at the former start. -/
def retire (z : Book n D) (i : Fin n) (l : Fin (D + 1)) (f : Layout n) : Book n D :=
  ⟨f, fun q ↦ survive (z.c q) (f.w q), z.s, z.j, fun q ↦ if q = i then l else z.l q⟩

private theorem survives {u v : ℝ} (h : survive u v ≠ 0) :
    u ≠ 0 ∧ survive u v = u ∧ v < 8 * u := by
  unfold survive at *
  split at h
  · rename_i hv
    exact ⟨h, ite_eq_left hv, hv⟩
  · contradiction

/-- The step preserves all invariants, including distances between rows removed
at different times and the charges at their original levels. -/
theorem Valid.after_retire {f : Layout n}
    (h : Valid x y a π K B z) (hf : Sound x y a π f) (move : Move a i z.g f)
    (hi : i ∈ z.g.U) (ci : z.c i = 0) (ai : 0 ≤ a i) (lo : 2 ^ l.val ≤ z.g.w i)
    (ch : Charged a K B z.s i l) : Valid x y a π K B (retire z i l f) := by
  refine ⟨hf, ?_, ?_, h.score, h.pay.trans (move.payment ai h.geom.nonneg ci h.credit),
    ?_, ?_⟩
  · intro q cq
    obtain ⟨old, eq, up⟩ := survives cq
    obtain ⟨hq, level, low, _, score, elig⟩ := h.live q old
    have qi : q ≠ i := by rintro rfl; contradiction
    simp only [retire, eq, ite_eq_right qi]
    exact ⟨move.erase.symm ▸ mem_erase.mpr ⟨qi, hq⟩, level,
      low.trans (move.kept q qi), up, score, elig⟩
  · intro u v cu cv e
    exact h.inj u v (survives cu).1 (survives cv).1 e
  · intro q hq
    change q ∈ f.U at hq
    rw [move.erase] at hq
    obtain ⟨qi, old⟩ := mem_erase.mp hq
    rcases h.history q old with paid | expired | ⟨c, self⟩
    · exact Or.inl paid
    · exact Or.inr (Or.inl (expired.trans (move.kept q qi)))
    have score := (h.live q c).2.2.2.2.1
    rw [self] at score
    right
    by_cases e : f.w q < 8 * z.c q
    · exact Or.inr ⟨by simpa only [retire, survive, ite_eq_left e] using c, self⟩
    · exact Or.inl (show 8 * z.s q ≤ f.w q by rw [score]; exact le_of_not_gt e)
  · intro q hq
    change q ∉ f.U at hq
    simp only [retire]
    by_cases e : q = i
    · subst q
      rw [ite_eq_left (rfl : i = i)]
      have bound := move.longer i
      rw [(h.geom.start i hi).1] at bound
      exact ⟨lo.trans bound, ch⟩
    have old : q ∉ z.g.U := by
      rw [move.erase] at hq
      exact fun v ↦ hq (mem_erase.mpr ⟨e, v⟩)
    obtain ⟨bound, paid⟩ := h.removed q old
    rw [ite_eq_right e]
    exact ⟨bound.trans (move.longer q), paid⟩

/-- A registration reduces the second summand. A removal reduces the first
and preserves the second, since expiration never resets scores. -/
def rank (z : Book n D) : ℕ := z.g.U.card + (remaining z).card

theorem Valid.step {R : Fin n → ℝ} (marks : OnlineMarks x a k K D B R)
    (ha : ∀ q, a q = dist (x q) (y q)) (h : Valid x y a π K B z)
    (hi : i ∈ z.g.U) (ci : z.c i = 0) (pos : 0 < z.g.w i)
    (lo : 2 ^ l.val ≤ z.g.w i) (up : z.g.w i < 2 * 2 ^ l.val) :
    ∃ u, Valid x y a π K B u ∧ rank u < rank z := by
  by_cases ok : ∃ j, markEligible x a K B l i j ∧ 4 * z.s j ≤ 2 ^ l.val
  · obtain ⟨j, elig, cheap⟩ := ok
    exact ⟨register z i j l, h.after_register marks hi ci lo up elig cheap,
      Nat.add_lt_add_left (register_decreases i cheap) _⟩
  have no : Blocked x a K B z i l :=
    fun j hj ↦ lt_of_not_ge fun e ↦ ok ⟨j, hj, e⟩
  obtain ⟨f, hf, move⟩ := h.geom.remove ha hi pos
  have ai : 0 ≤ a i := by rw [ha]; exact dist_nonneg
  refine ⟨retire z i l f, h.after_retire hf move hi ci ai lo (h.charge marks hi ci up no), ?_⟩
  change f.U.card + (remaining z).card < z.g.U.card + (remaining z).card
  rw [move.erase]
  exact Nat.add_lt_add_right (card_erase_lt_of_mem hi) _

end OnlineMetricMatching.PathAllocation.OfflineMarks
