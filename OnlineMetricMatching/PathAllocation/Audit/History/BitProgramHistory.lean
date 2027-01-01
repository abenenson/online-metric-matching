module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace
public import OnlineMetricMatching.RunningTime.Guarantee

/-!
# Bounded transcripts

A `History` follows setup and each response on the ports of the actual input.
Its indices include the final machine state and every answer, newest first.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

variable {X : Type} [MetricSpace X] {k T n L M : ℕ}

/-- The empty transcript includes setup. A new request pays for receipt, refreshes
the query allowance and pays for output after the response. The earlier answers
come unchanged from the history of the tail. -/
inductive History (L : ℕ) (P : Program) (v : Fin k → X) (ω : Tape T) :
    {n : ℕ} → (Fin n → X) → State → (Fin n → ℕ) → Prop where
  | setup {x : Fin 0 → X} {s : State} :
      Trace (Bounded L) ⟨fun i j ↦ dist (v i) (v j), none, ω⟩ P.setup (initial k) s →
      History L P v ω x s Fin.elim0
  | arrive {n : ℕ} {x : Fin (n + 1) → X} {s t : State} {a : Fin n → ℕ} :
      History L P v ω (Fin.tail x) s a →
      Trace (Bounded L) ⟨fun i j ↦ dist (v i) (v j), some (fun i ↦ dist (x 0) (v i)), ω⟩
        P.respond { s.tick with remaining := k } t →
      History L P v ω x t.tick (Fin.cons (t.nat 0) a)

variable {P : Program} {v : Fin k → X} {ω : Tape T} {x : Fin n → X} {s : State}
  {a : Fin n → ℕ}

/-- Erasing the checks gives the exact run, including its full answer vector. -/
theorem History.run (h : History L P v ω x s a) : P.run v ω x = some (s, a) := by
  induction h with
  | setup ht =>
    rw [Program.run]
    simp only [bind, ht.run, Option.bind_some, pure]
  | arrive _ ht ih =>
    rw [Program.run]
    simp only [bind, ih, Option.bind_some, Program.arrive, ht.run, pure]
    rfl

/-- Relaxing the height preserves every state and answer in the history. -/
theorem History.mono (h : History L P v ω x s a) (hle : L ≤ M) :
    History M P v ω x s a := by
  induction h with
  | setup ht => exact .setup (ht.mono hle)
  | arrive _ ht ih => exact .arrive ih (ht.mono hle)

/-- Integer registers are bounded by the input count plus elapsed ticks. -/
theorem History.nat_bound (h : History L P v ω x s a) : NatBound k s := by
  induction h with
  | setup ht =>
    apply (ht.nat_bound ?_).2
    intro i
    by_cases hi : i = 0 <;> simp [initial, hi]
  | arrive _ ht ih =>
    have hb := (ht.nat_bound (b := k) (fun i ↦ (ih i).trans (Nat.le_succ _))).2
    exact fun i ↦ (hb i).trans (Nat.le_succ _)

/-- The entire real bank fits, even when setup or a response ran no primitives. -/
theorem History.real_bound (h : History L P v ω x s a) : RealBound L s := by
  induction h with
  | setup ht => exact ht.real_bound fun _ ↦ Fits.zero.mono (Nat.zero_le _)
  | arrive _ ht ih => exact ht.real_bound ih

end OnlineMetricMatching.PathAllocation.BitTrace
