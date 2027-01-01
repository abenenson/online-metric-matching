module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayMarkAuditCore

/-!
# Checking the online marker at every level and arrival

`program_checks` covers initialization, intermediate maxima and final scales.
The acceptance policy need only recognize input costs, thresholds and outputs.
Each intermediate maximum is one of the values already accepted.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkAudit

open LocalArrays ArrayMarkProgram TwoPass
open Watch (Accepts Basic)

variable {X : Type} [MetricSpace X] [Nonempty X] {n b : ℕ} {u : Input}
  (E : Env X n u b) {Q : ScalarChecks} {m : Mem} {F : Fin n → ℕ} {Y : Fin n → ℝ}
  {l : ℕ} {t : Fin n}

/-- A maximum selects an operand, so no closure property of the policy is needed. -/
theorem running_accepts (costs : ∀ i, Accepts Q (E.a i))
    (thresholds : ∀ p ≤ markTop u.k, Accepts Q (threshold u.k p))
    (hl : l ≤ markTop u.k + 1) (i : Fin n) : Accepts Q (E.running l i) := by
  induction l with
  | zero => exact costs i
  | succ p ih =>
    have old := ih (Nat.le_of_succ_le hl)
    have fresh := thresholds p (Nat.le_of_succ_le_succ hl)
    rw [Env.running, Env.advance, max_def]
    split_ifs <;> assumption

/-- Use the saved decision in the state just before the real write. -/
theorem arrival_checks (st : Static Q u) (h : Tables E m (E.bits l t.val) Y)
    (hl : l ≤ markTop u.k) (reg : m.nat 0 = l) (ht : m.nat 2 = t.val)
    (accepted : Accepts Q (E.advance l Y t)) : arrival.checks Q u m := by
  obtain ⟨_, keep, tab, dec⟩ := save_spec E h hl reg ht
  have lev := (keep 0 (by decide)).trans reg
  have idx := (keep 1 (by decide)).trans ht
  have v := raise_read E tab hl lev idx rfl dec
  rw [arrival, Stmt.checks, Stmt.checks]
  exact ⟨st.save _, score_checks E st idx v (by unfold scratchSize; omega) st.raise accepted,
    st.spend _⟩

/-- At time t the current row still holds its entry value. Only earlier rows
have been replaced by their new maxima. -/
theorem oneLevel_checks (basic : Basic Q) (st : Static Q u) (h : Tables E m F Y)
    (hl : l ≤ markTop u.k) (reg : m.nat 0 = l)
    (accepted : ∀ i, Accepts Q (E.advance l Y i)) : oneLevel.checks Q u m := by
  obtain ⟨_, k, tab⟩ := reset_spec E h l
  let I := fun (p : ℕ) (a : Mem) ↦ a.nat 0 = l ∧
    Tables E a (E.bits l p) (mix Y (E.advance l Y) p)
  have init : I 0 (reset.run u m) :=
    ⟨(k 0 (by decide)).trans reg, by rw [mix_zero]; exact tab⟩
  rw [oneLevel, Stmt.checks]
  refine ⟨st.reset _, (traverse_checks (body := arrival) basic st.rows (by decide : 1 < 4)
    (n_read E) (n_le E) (scratch E (by unfold scratchSize; omega)) I
    (fun h f ↦ ⟨(keep_frame f 0 (by decide)).trans h.1, h.2.frame f⟩) init ?_).1⟩
  rintro p hp a idx ⟨lev, rep⟩
  let t : Fin n := ⟨p, hp⟩
  obtain ⟨safe, keep, out⟩ := arrival_spec E (t := t) rep hl lev idx
  have eq : E.advance l (mix Y (E.advance l Y) p) t = E.advance l Y t := by
    simp [Env.advance, mix, t]
  rw [eq, mix_step Y (E.advance l Y) t] at out
  exact ⟨safe, arrival_checks E st (t := t) rep hl lev idx (by rw [eq]; exact accepted t),
    keep, (keep 0 (by decide)).trans lev, out⟩

/-- The outer traversal tracks the maxima after precisely p levels. -/
theorem levels_checks (basic : Basic Q) (st : Static Q u) (h : Tables E m F E.a)
    (costs : ∀ i, Accepts Q (E.a i))
    (thresholds : ∀ p ≤ markTop u.k, Accepts Q (threshold u.k p)) :
    (ArrayMarkProgram.count.traverse 4 0 oneLevel).checks Q u m ∧
      ∃ G, Tables E ((ArrayMarkProgram.count.traverse 4 0 oneLevel).run u m) G
        (E.running (markTop u.k+1)) := by
  let I := fun p a ↦ ∃ G, Tables E a G (E.running p)
  refine traverse_checks basic st.levels (by decide : 0 < 4) (count_read E) (levelCount_le E)
    (scratch E (by unfold scratchSize; omega)) I
    (fun ⟨G, tab⟩ f ↦ ⟨G, tab.frame f⟩) ⟨F, by rw [Env.running]; exact h⟩ ?_
  rintro p hp a idx ⟨G, tab⟩
  have hl := Nat.le_of_lt_succ hp
  obtain ⟨safe, keep, next⟩ := oneLevel_spec E tab hl idx
  have checked := oneLevel_checks E basic st tab hl idx (by
    intro i
    have v := running_accepts E costs thresholds (l := p+1) hp i
    rw [Env.running] at v
    exact v)
  exact ⟨safe, checked, keep, _, by rw [Env.running]; exact next⟩

/-- Check all executed marker instructions starting from the answer slice alone.
The first sweep overwrites the old scores before any maximum uses them. -/
theorem program_checks (basic : Basic Q) (st : Static Q u)
    (ans : ∀ i : Fin n, m.nat (2*(8+i.val)+1) = E.ans i)
    (costs : ∀ i, Accepts Q (E.a i))
    (thresholds : ∀ l ≤ markTop u.k, Accepts Q (threshold u.k l))
    (outputs : ∀ i, Accepts Q (E.output i)) : program.checks Q u m := by
  let flags₀ := fun i : Fin n ↦ m.nat (2*(8+u.k+i.val)+1)
  let scores₀ := fun i : Fin n ↦ m.real (2*(8+i.val)+1)
  have start : Tables E m flags₀ scores₀ := ⟨ans, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨init, tab⟩ := sweep_checks E basic st start E.a (ArrayMarkProgram.cost time)
    (by unfold scratchSize; omega) (fun t m idx h ↦
      cost_read E h ⟨show 1 < 4 by decide, idx⟩) st.initial costs
  obtain ⟨levels, _, maxes⟩ := levels_checks E basic st tab costs thresholds
  obtain ⟨finish, _⟩ := sweep_checks E basic st maxes E.output finishScore
    (by unfold scratchSize; omega) (fun t m idx h ↦
      finish_read E h idx (by simp [mix])) st.finish outputs
  rw [program, Stmt.checks, Stmt.checks]
  exact ⟨init, levels, finish⟩

end OnlineMetricMatching.PathAllocation.ArrayMarkAudit
