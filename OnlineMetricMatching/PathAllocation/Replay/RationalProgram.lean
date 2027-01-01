module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitProgram
public import OnlineMetricMatching.PathAllocation.Replay.RationalMachine
public import OnlineMetricMatching.PathAllocation.Replay.RationalSizes

/-!
# Rational replay of finite-word histories

`program` runs the two commands of a fixed program on supplied rational tables.
Only `arrive` serves a request. Its arguments include neither the transcript nor
the number of requests. `replay_history` identifies the answers and final state
on every prefix, including setup. `fitsInput_of_tables` transfers entry heights
to the distance bounds used to obtain a history.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.RationalMachine

open RunningTime (Program)

variable {k T n L b : ℕ}

/-- Setup starts with the copy count in register zero and one initialization tick. -/
def initial (k : ℕ) : State where
  nat := Function.update (fun _ ↦ 0) 0 k
  real := fun _ ↦ 0
  ticks := 1
  draws := 0
  remaining := 0

/-- Each bit supplies its own rational endpoint, even on an unused part of the tape. -/
def tape (w : Fin T → Fin 2) : Fin T → ℚ := fun i ↦ (w i).val

/-- Setup has no request port. -/
def setup (P : Program) (copies : Fin k → Fin k → ℚ) (w : Fin T → Fin 2) : Option State :=
  run ⟨copies, none, tape w⟩ P.setup (initial k)

/-- Charge receipt, refresh the query allowance for this row and charge label output. -/
def arrive (P : Program) (copies : Fin k → Fin k → ℚ) (w : Fin T → Fin 2)
    (row : Fin k → ℚ) (s : State) : Option State := do
  let t ← run ⟨copies, some row, tape w⟩ P.respond { s.tick with remaining := k }
  return t.tick

/-- Execute the older prefix first. Only the persistent state passes to the next response.
The returned answers have the same newest-first order as the rows. -/
def program (P : Program) (copies : Fin k → Fin k → ℚ) (w : Fin T → Fin 2) :
    {n : ℕ} → (Fin n → Fin k → ℚ) → Option (State × (Fin n → ℕ))
  | 0, _ => do
    let r ← setup P copies w
    return (r, Fin.elim0)
  | _ + 1, rows => do
    let (r, a) ← program P copies w (Fin.tail rows)
    let t ← arrive P copies w (rows 0) r
    return (t, Fin.cons (t.nat 0) a)

variable {X : Type} [MetricSpace X] {v : Fin k → X} {x : Fin n → X}
  {copies : Fin k → Fin k → ℚ} {rows : Fin n → Fin k → ℚ}
  {w : Fin T → Fin 2} {P : Program} {s : RunningTime.State} {a : Fin n → ℕ}

/-- Casting the rational tape gives the specified word embedding coordinate by coordinate. -/
theorem tape_toReal (w : Fin T → Fin 2) :
    (fun i ↦ (tape w i : ℝ)) = FairTape.embed w := by
  exact funext fun i ↦ Rat.cast_natCast (w i).val

/-- Thresholding recovers the whole word, including bits never drawn. -/
theorem pack_tape (w : Fin T → Fin 2) :
    FairTape.pack (fun i ↦ (tape w i : ℝ)) = w := by
  rw [tape_toReal, FairTape.pack_embed]

/-- The two initial states agree in all registers and counters. -/
theorem initial_toReal (k : ℕ) : (initial k).toReal = RunningTime.initial k := by
  simp [initial, State.toReal, RunningTime.initial, Function.comp_def]

/-- Replay setup on the supplied copy table, without a request row. -/
theorem replay_setup (hc : ∀ i j, (copies i j : ℝ) = dist (v i) (v j))
    (ht : BitTrace.Trace (BitTrace.Bounded L)
      ⟨fun i j ↦ dist (v i) (v j), none, FairTape.embed w⟩ P.setup (RunningTime.initial k) s) :
    ∃ r, setup P copies w = some r ∧ r.toReal = s := by
  unfold setup
  apply replay (L := L)
  simpa only [Ports.toReal, hc, Option.map_none, tape_toReal, initial_toReal] using ht

/-- Replay a single response. The witness is the state just before the output tick. -/
theorem replay_arrive {row : Fin k → ℚ} {y : X} (r : State)
    (hc : ∀ i j, (copies i j : ℝ) = dist (v i) (v j))
    (hr : ∀ j, (row j : ℝ) = dist y (v j))
    (ht : BitTrace.Trace (BitTrace.Bounded L)
      ⟨fun i j ↦ dist (v i) (v j), some (fun j ↦ dist y (v j)), FairTape.embed w⟩
      P.respond { r.toReal.tick with remaining := k } s) :
    ∃ u : State, arrive P copies w row r = some u.tick ∧ u.toReal = s := by
  have h : BitTrace.Trace (BitTrace.Bounded L) (Ports.mk copies (some row) (tape w)).toReal
      P.respond ({ r.tick with remaining := k } : State).toReal s := by
    simpa only [Ports.toReal, hc, Option.map_some, hr, tape_toReal] using! ht
  obtain ⟨u, hu, he⟩ := replay h
  refine ⟨u, ?_, he⟩
  rw [arrive, hu]
  rfl

/-- Replay any bounded history on any rational tables representing its input.
Equality of states includes ticks, draws and the remaining query allowance.
There is no restriction on the prefix length or the input height. -/
theorem replay_history (h : BitTrace.History L P v (FairTape.embed w) x s a)
    (hc : ∀ i j, (copies i j : ℝ) = dist (v i) (v j))
    (hr : ∀ i j, (rows i j : ℝ) = dist (x i) (v j)) :
    ∃ r : State, program P copies w rows = some (r, a) ∧ r.toReal = s := by
  induction h with
  | setup ht =>
    obtain ⟨r, hrun, he⟩ := replay_setup hc ht
    refine ⟨r, ?_, he⟩
    rw [program, hrun]
    rfl
  | arrive _ ht ih =>
    obtain ⟨r, hrun, rfl⟩ := ih (rows := Fin.tail rows) (fun i j ↦ hr i.succ j)
    obtain ⟨u, hu, rfl⟩ := replay_arrive r hc (hr 0) ht
    refine ⟨u.tick, ?_, rfl⟩
    rw [program, hrun]
    simp only [bind, Option.bind_some, hu, pure]
    rfl

/-- The reduced numerator and denominator themselves witness the representation bound. -/
theorem fits_of_height {q : ℚ} (hq : RatHeight b q) : Fits b (q : ℝ) := by
  refine ⟨q.num, q.den, by exact_mod_cast q.den_pos, hq.1, ?_, ?_⟩
  · exact_mod_cast hq.2
  · rw [Int.cast_natCast, Rat.cast_def]

/-- Entrywise heights of the supplied copy and request tables suffice for `FitsInput`. -/
theorem fitsInput_of_tables (hc : ∀ i j, (copies i j : ℝ) = dist (v i) (v j))
    (hr : ∀ i j, (rows i j : ℝ) = dist (x i) (v j))
    (bc : ∀ i j, RatHeight b (copies i j)) (br : ∀ i j, RatHeight b (rows i j)) :
    FitsInput b v x := by
  constructor
  · intro i j
    rw [← hc]
    exact fits_of_height (bc i j)
  · intro i j
    rw [← hr]
    exact fits_of_height (br i j)

end OnlineMetricMatching.PathAllocation.RationalMachine
