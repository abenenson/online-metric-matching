module

public import OnlineMetricMatching.PathAllocation.Replay.BitPricedHistory
public import OnlineMetricMatching.PathAllocation.Replay.RationalProgram

/-!
# One matching program on real and rational inputs

`BitProgramBound.rationalProgramBound` prices the bounded history on each fair
word and replays it on reduced rational tables. The copy table is available
at setup. Each response sees only the current request row and the copy table.
Table existence is a mathematical consequence of `FitsInput`. Execution takes
the tables as input and needs no conversion from arbitrary real numbers.

The bill uses `BitTrace.tickPrice` at capacity `historyWidth`. Each tick reserves
scans of the dense natural and rational banks, input and control records, and
schoolbook arithmetic with fraction reduction. Signed words have width
`2 * historyWidth P k T L b + 3`. The clock includes initialization, setup,
receipt and output. This bound concerns that fixed pricing model only.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open RunningTime BitTrace
open scoped BigOperators

/-- Choose reduced entries without increasing the height. For an empty prefix
the second table has no rows, while the copy table still supplies setup. -/
theorem FitsInput.tables {X : Type} [MetricSpace X] {k n b : ℕ}
    {v : Fin k → X} {x : Fin n → X} (hf : FitsInput b v x) :
    ∃ (copies : Fin k → Fin k → ℚ) (rows : Fin n → Fin k → ℚ),
      (∀ i j, (copies i j : ℝ) = dist (v i) (v j)) ∧
      (∀ i j, (rows i j : ℝ) = dist (x i) (v j)) ∧
      (∀ i j, RatHeight b (copies i j)) ∧ ∀ i j, RatHeight b (rows i j) := by
  choose copies hc using fun i j ↦ (hf.1 i j).reduced
  choose rows hr using fun i j ↦ (hf.2 i j).reduced
  exact ⟨copies, rows, fun i j ↦ (hc i j).1, fun i j ↦ (hr i j).1,
    fun i j ↦ (hc i j).2, fun i j ↦ (hr i j).2⟩

/-- One clock fixes the tape length and one pair of polynomials bounds heights
and prices for every input. The rules precede the prefix and its height. For
each word a single real endpoint works for every representation of the input
at that height. The bill charges exactly the elapsed ticks at the padded rate. -/
def RationalProgramBound : Prop :=
  ∃ (P : Program) (A d : ℕ) (C : ℝ), 0 < C ∧ ∃ B e B' e' : ℕ,
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
      let T := A * (k + 1)^d
      let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
      Solves P v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
        (∀ w, Realizes P v (FairTape.embed w) (R w)) ∧
        (∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
          (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) (b : ℕ),
          FitsInput b v x → ∀ w,
            let L := B * (k + b + 1)^e
            let W := historyWidth P k T L b
            let a := fun i ↦ ((R w).run x hn i).val
            ∃ s, History L P v (FairTape.embed w) x s a ∧ s.ticks ≤ T ∧
              P.run v (FairTape.embed w) x = some (s, a) ∧
              PricedHistory L b W P v w x s a (s.ticks * tickPrice W) ∧
              s.ticks * tickPrice W ≤ B' * (k + b + 1)^e' ∧
              ∀ (copies : Fin k → Fin k → ℚ) (rows : Fin n → Fin k → ℚ),
                (∀ i j, (copies i j : ℝ) = dist (v i) (v j)) →
                (∀ i j, (rows i j : ℝ) = dist (x i) (v j)) →
                (∀ i j, RatHeight b (copies i j)) → (∀ i j, RatHeight b (rows i j)) →
                ∃ r : RationalMachine.State,
                  RationalMachine.program P copies w rows = some (r, a) ∧ r.toReal = s

/-- Price and replay the very history supplied by the finite-word guarantee. -/
theorem BitProgramBound.rationalProgramBound (h : BitProgramBound) : RationalProgramBound := by
  obtain ⟨P, A, d, C, hC, B, e, bound⟩ := h
  obtain ⟨B', e', price⟩ := PricedHistory.polynomial P A d B e
  refine ⟨P, A, d, C, hC, B, e, B', e', ?_⟩
  intro X _ k hk v T ratio
  obtain ⟨hs, R, hr, hc, histories⟩ := bound X k hk v
  refine ⟨hs, R, hr, hc, ?_⟩
  intro n x hn b hf w L W a
  obtain ⟨s, hist, ht⟩ := histories n x hn b hf w
  have hnk : n ≤ k := by simpa only [Fintype.card_fin] using hn
  obtain ⟨bill, cost⟩ := price X k b n v x w s a hist hf hnk ht
  refine ⟨s, hist, ht, hist.run, bill, cost, ?_⟩
  intro copies rows hcopies hrows _ _
  exact RationalMachine.replay_history hist hcopies hrows

/-- Project the real guarantee with the original program, clock and constant. -/
theorem RationalProgramBound.polynomialMatchingBound (h : RationalProgramBound) :
    PolynomialMatchingBound := by
  obtain ⟨P, A, d, C, hC, _, _, _, _, bound⟩ := h
  exact ⟨P, A, d, C, hC, fun X _ k hk v ↦ (bound X k hk v).1⟩

end OnlineMetricMatching.PathAllocation
