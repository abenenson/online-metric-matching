module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitProgramHistory
public import OnlineMetricMatching.PathAllocation.Audit.History.BitProgramTape
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FairTape

/-!
# One uniform program with bounded fair-bit histories

`BitProgramBound` keeps the real-tape guarantee and adds a rational height
certificate on every finite word, with the same clock and expected cost bound.
`bitProgramBound_of_driverHistory` reduces this to checking successful runs of
the replay driver. Pricing a bit simulation is a separate step.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open RunningTime RunningTime.RAM BitTrace
open scoped BigOperators

/-- Only distances accessible to the machine need rational representations. -/
def FitsInput {X : Type} [MetricSpace X] {k n : ℕ} (b : ℕ) (v : Fin k → X)
    (x : Fin n → X) : Prop :=
  (∀ i j, Fits b (dist (v i) (v j))) ∧ ∀ i j, Fits b (dist (x i) (v j))

/-- The same program, clock and ratio serve both tape laws. The word-indexed
rules precede all histories and input heights. Only the transcript certificate
requires a height bound on distances. -/
def BitProgramBound : Prop :=
  ∃ (P : Program) (A d : ℕ) (C : ℝ), 0 < C ∧ ∃ B e : ℕ,
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
      let T := A * (k + 1)^d
      let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
      Solves P v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
        (∀ w, Realizes P v (FairTape.embed w) (R w)) ∧
        (∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
          (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) (b : ℕ),
          FitsInput b v x → ∀ w, ∃ s,
            History (B * (k + b + 1)^e) P v (FairTape.embed w) x s
              (fun i ↦ ((R w).run x hn i).val) ∧ s.ticks ≤ T

/-- The implementation obligation only concerns successful runs within the
actual tape budget. Neither a rule nor a cost assertion is part of this input. -/
def DriverHistory (policy : Cmd) (height : ℕ → ℕ) : Prop :=
  ∀ (X : Type) [MetricSpace X] (k T : ℕ), 1 ≤ k → (k + 1)^29 ≤ T →
    ∀ (v : Fin k → X) (n : ℕ) (x : Fin n → X), n ≤ Fintype.card (Fin k) →
      ∀ b : ℕ, FitsInput b v x → ∀ (w : Fin T → Fin 2) (s : State) (a : Fin n → ℕ),
        let P := driver 29 40 (RunningTime.Doubling.respondCmd policy)
        P.run v (FairTape.embed w) x = some (s, a) → s.ticks ≤ T →
          History (height (k + b + T)) P v (FairTape.embed w) x s a

/-- Forgetting the bounded finite-word histories leaves the real RAM guarantee. -/
theorem BitProgramBound.polynomialMatchingBound (h : BitProgramBound) :
    PolynomialMatchingBound := by
  obtain ⟨P, A, d, C, hC, _, _, h⟩ := h
  exact ⟨P, A, d, C, hC, fun X _ k hk v ↦ (h X k hk v).1⟩

/-- Substitute the clock into a dominating monomial. The height function
itself need not be monotone. -/
private theorem height_bound {height : ℕ → ℕ} (hp : Poly height) (A d : ℕ) :
    ∃ B e : ℕ, ∀ k b : ℕ, height (k + b + A * (k + 1)^d) ≤ B * (k + b + 1)^e := by
  obtain ⟨D, r, hd⟩ := hp
  have h : Poly (fun z ↦ D * (z + A * (z + 1)^d + 1)^r) := by
    repeat' first | exact Poly.input | apply Poly.const | apply Poly.add | apply Poly.mul |
      apply Poly.pow
  obtain ⟨B, e, hb⟩ := h
  refine ⟨B, e, fun k b ↦ (hd _).trans (le_trans ?_ (hb (k + b)))⟩
  dsimp only
  gcongr
  exact Nat.le_add_right k b

/-- Lift the successful-run certificates to a single polynomial in the input
parameters. The lower bound needed by the certificates follows from setup on
the very clock returned by `FairTape.bounds`. -/
theorem bitProgramBound_of_driverHistory {N : ℕ} {C : ℝ} {policy : Cmd}
    {clock height : ℕ → ℕ} (hp : Poly clock) (hC : 0 ≤ C)
    (h : TapePolicy.Implementation N 12 C policy clock) (hh : Poly height)
    (hist : DriverHistory policy height) : BitProgramBound := by
  obtain ⟨A, d, D, hD, bound⟩ := FairTape.bounds hp hC h
  obtain ⟨B, e, hb⟩ := height_bound hh A d
  refine ⟨driver 29 40 (RunningTime.Doubling.respondCmd policy), A, d, D, hD, B, e, ?_⟩
  intro X _ k hk v T ratio
  obtain ⟨hs, R, hr, hc⟩ := bound X k hk v
  refine ⟨hs, R, hr, hc, ?_⟩
  intro n x hn b hf w
  obtain ⟨s, run, ht⟩ := hr w x hn
  have tr := hist X k T hk (driver_tape_le hs) v n x hn b hf w s _ run ht
  exact ⟨s, tr.mono (hb k b), ht⟩

end OnlineMetricMatching.PathAllocation
