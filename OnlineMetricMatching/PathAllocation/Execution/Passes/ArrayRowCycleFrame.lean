module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayRowCycle

/-! Initialization and preservation of the data carried between arrivals. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRowCycle

open LocalArrays ArrayLayout
open ArrayEnsembleTests (order)
open scoped Classical

variable {X L : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype L]
  {n b : ℕ} {u : Input} {a m : Mem} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
  {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}
  {h : ArrayBatch.Inputs u b v f x e D run Ω y} {r : Fin (u.k^24 * u.k^8)} {i : ℕ}

theorem bounds (hb : budget cost u.k ≤ b) (run : Fin 2) :
    ArrayBatch.budget cost u.k ≤ b ∧ ArraySelected.budget u.k ≤ b ∧
    ArrayDraw.budget u.k ≤ b ∧ room run ≤ b := by
  have rest := (Nat.le_add_right _ _).trans hb
  have both := (Nat.le_add_right _ _).trans rest
  have scratch : room 0 + room 1 ≤ b := (Nat.le_add_left ..).trans hb
  refine ⟨(Nat.le_add_right ..).trans both, (Nat.le_add_left ..).trans both,
    (Nat.le_add_left ..).trans rest, ?_⟩
  fin_cases run
  · exact (Nat.le_add_right ..).trans scratch
  · exact (Nat.le_add_left ..).trans scratch

/-- Only odd real mark cells and natural entries in the local tables matter. -/
theorem Inv.through (old : Inv h r i a)
    (real : ∀ j, entry ℝ m (8+j) = entry ℝ a (8+j))
    (nat : ∀ d j, entry ℕ m (base u.k d+j) = entry ℕ a (base u.k d+j)) :
    Inv h r i m := by
  let _ := order e
  let _ : ScanOrder L := ⟨_, f⟩
  refine ⟨?_, { old.plan with cells := fun p q ↦ (nat 0 _).trans (old.plan.cells p q) },
    old.time, ?_⟩
  · intro j hj
    rw [old.marks j hj, ArrayGameInput.markAt, ArrayGameInput.markAt]
    split
    · rfl
    exact (real j).symm
  refine ⟨⟨?_, fun j ↦ (nat 8 _).trans (old.selected.1.tokens j)⟩,
    fun j ↦ (nat 9 _).trans (old.selected.2.virtual j),
    fun l ↦ (nat 10 _).trans (old.selected.2.physical l)⟩
  intro j p
  refine Eq.trans ?_ (old.selected.1.rows j p)
  unfold ArrayRows.value ArrayRows.cell
  rw [Nat.add_assoc (base u.k 7), nat, nat]

theorem Inv.through_frame {l t : ℕ} (old : Inv h r i a) (fr : Frame l t a m) :
    Inv h r i m :=
  old.through (fun _ ↦ fr.entry_eq ℝ _) (fun _ _ ↦ fr.entry_eq ℕ _)

private theorem answer_cell (a : Mem) {j q : ℕ} (lt : 8+j < q) (w : ℕ) :
    entry ℕ (a.putN (passAddress j) w) q = entry ℕ a q := by
  have ne : 2*q+1 ≠ passAddress j :=
    (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2))).ne'
  exact Function.update_of_ne ne w a.nat

/-- Storing this or any other chronological answer leaves the state intact. -/
theorem Inv.through_answer {j : ℕ} (old : Inv h r i a) (hj : j < u.k) (w : ℕ) :
    Inv h r i (a.putN (passAddress j) w) := by
  apply Inv.through old
  · intro l
    rfl
  intro d l
  exact answer_cell a ((Nat.add_lt_add_left hj 8).trans_le
    ((pass_before d (le_refl u.k)).trans (Nat.le_add_right _ l))) w

/-- Start with the diagonal plan, zero ensemble counts and identity copy map. -/
theorem init_spec (h : ArrayBatch.Inputs u b v f x e D run Ω y) (r : Fin (u.k^24*u.k^8))
    (hb : budget cost u.k ≤ b) (st : Static Q u run)
    (marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j) :
    Watch.Spec (Q u.k) u b 1 {0,7,10} ∅ a init ∧ Inv h r 0 (init.run u a) := by
  let _ := order e
  let _ : ScanOrder L := ⟨_, f⟩
  let g := (ConcreteEngine.engine X h.hk).batched D Ω v h.hk
  obtain ⟨batch, selected, _⟩ := bounds hb run
  obtain ⟨start, plan⟩ := ArrayPlanStart.start_trace (a := a) h.hk
    (ArrayBatch.start_le batch) h.metric h.hm h.hmk (fun _ ↦ rfl) g y
  have hk := h.hk
  have hs := h.metric.sites_le
  have hm := h.hm
  have hl := hm.symm.trans_le h.hmk
  obtain ⟨clear, state⟩ :=
    let _ := (SampleTree.H D Ω).leafMetric
    ArraySelected.init_spec (a := ArrayPlanStart.start.run u a)
      (g.policy v Prod.fst) (ArrayEnsembleTests.L e D Ω) r y selected hk hs hm hl
  have both : Runs u b 1 {0,7,10} ∅ a init :=
    (start.seq clear).weaken le_rfl (by decide) (by decide)
  refine ⟨⟨both, st.start a⟩, h.marks_keep marks both.effect, ?_, Nat.zero_le _, ?_⟩
  · rw [init, Stmt.run, Nat.zero_mul]
    exact ArrayPoolProgram.plan_keep clear.effect (by decide) plan
  · rw [init, Stmt.run]
    exact state

end OnlineMetricMatching.PathAllocation.ArrayRowCycle
