module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace
public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysOutput

/-!
# Instructions that only move real values

`BitTrace.Trace.copyOnly` checks a successful run at its original endpoints.
The array compiler uses these commands for address calculations, scalar
fetches, comparisons, assignments from temporaries and output.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open RunningTime RunningTime.RAM

namespace BitTrace

/-- The only changes to the real bank copy a real register, possibly indirectly. -/
def CopyOnly : Op → Prop
  | .zero .. | .succ .. | .pred .. | .copyN .. | .loadN .. | .storeN ..
  | .copyR .. | .loadR .. | .storeR .. => True
  | _ => False

instance (o : Op) : Decidable (CopyOnly o) := by
  cases o <;> simp only [CopyOnly] <;> infer_instance

/-- Decide the syntactic condition without evaluating any machine test. -/
instance decidableAllCopy : ∀ c : Cmd, Decidable (AllOps CopyOnly c)
  | .op o => inferInstanceAs (Decidable (CopyOnly o))
  | .seq a b | .branch _ a b => by
    letI := decidableAllCopy a
    letI := decidableAllCopy b
    exact inferInstanceAs (Decidable (AllOps CopyOnly a ∧ AllOps CopyOnly b))
  | .loop _ a => decidableAllCopy a

variable {k T L : ℕ} {p : Ports k T} {s t : State}

private theorem CopyOnly.step {o : Op} (ho : CopyOnly o)
    (run : o.apply p s.tick = some t) (hs : RealBound L s) :
    Field o ∧ RealBound L t := by
  have copy (d a : ℕ) : RealBound L (s.tick.putR d (s.real a)) := by
    intro i
    by_cases e : i = d
    · simpa [State.putR, e] using hs a
    simpa [State.putR, State.tick, e] using hs i
  cases o <;> simp only [CopyOnly] at ho
  all_goals
    cases Option.some.inj run
    exact ⟨trivial, by first | exact hs | exact copy _ _⟩

/-- A successful copy-only command preserves the real height allowance,
including every intermediate state, even inside nested counted loops. -/
theorem Trace.copyOnly {c : Cmd} (run : c.run p s = some t) (all : AllOps CopyOnly c)
    (hs : RealBound L s) : Trace (Bounded L) p c s t ∧ RealBound L t :=
  (Trace.of_allOps run all).bounded hs fun _ _ _ he ho hu _ ↦ CopyOnly.step ho he hu

end BitTrace

namespace LocalArrays

open BitTrace

theorem literal_copyOnly (d n : ℕ) : AllOps CopyOnly (literal d n) := by
  induction n with
  | zero => exact True.intro
  | succ _ ih => exact ⟨ih, True.intro⟩

theorem point_copyOnly (base : ℕ) (i : Addr) : AllOps CopyOnly (point base i) := by
  cases i with
  | direct i => exact ⟨literal_copyOnly 1 i, True.intro⟩
  | indirect i => exact ⟨⟨literal_copyOnly 1 i, True.intro⟩, True.intro, True.intro⟩

theorem fetchN_copyOnly (d base : ℕ) (i : Addr) : AllOps CopyOnly (fetchN d base i) :=
  ⟨point_copyOnly base i, True.intro⟩

theorem fetchR_copyOnly (d base : ℕ) (i : Addr) : AllOps CopyOnly (fetchR d base i) :=
  ⟨point_copyOnly base i, True.intro⟩

theorem N.copyOnly (e : N) : AllOps CopyOnly e.code := by
  cases e with
  | lit v => exact literal_copyOnly 96 v
  | read src => exact fetchN_copyOnly 96 31 src
  | succ i | pred i => exact ⟨fetchN_copyOnly 96 31 (.direct i), True.intro⟩
  | request i => exact fetchN_copyOnly 96 85 (.indirect i)
  | size | copies | rows => exact True.intro

theorem pairR_copyOnly (i j : ℕ) : AllOps CopyOnly (pairR i j) :=
  ⟨fetchR_copyOnly 96 31 (.direct i), fetchR_copyOnly 97 31 (.direct j)⟩

theorem Guard.copyOnly (g : Guard) : AllOps CopyOnly g.code := by
  cases g with
  | natLE i j => exact ⟨fetchN_copyOnly 96 31 (.direct i), fetchN_copyOnly 97 31 (.direct j)⟩
  | realLE i j => exact pairR_copyOnly i j

/-- The entire output loop copies natural answers without enlarging the real bank. -/
theorem emit_copyOnly (start : ℕ) : AllOps CopyOnly (emit start) :=
  ⟨point_copyOnly 31 (.direct start), by decide⟩

end LocalArrays
end OnlineMetricMatching.PathAllocation
