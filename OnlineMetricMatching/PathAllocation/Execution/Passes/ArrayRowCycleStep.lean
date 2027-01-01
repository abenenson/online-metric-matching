module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayRowCycleHeader

/-! Join physical batching to the selected integral service for a single arrival. -/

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

/-- At chronological step i, leave the selected copy number in slot 2.
Its specification refers to the final newest-first tuple, so the enclosing
loop can store the result immediately. -/
theorem cycle_spec (h : ArrayBatch.Inputs u b v f x e D run Ω y)
    (hu : 1 ≤ u.m) (ok : ArrayBatch.Solves Q solve cost)
    (hb : budget cost u.k ≤ b) (st : Static Q u run)
    (draw : ∀ m : Mem, (rowExpr run).eval u m () = r.val)
    (hi : i < n) (idx : a.nat 0 = i) (old : Inv h r i a) :
    Watch.Spec (Q u.k) u b 1 {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} {0,1} a
      (cycle solve run) ∧
    Inv h r (i+1) ((cycle solve run).run u a) ∧
    ((cycle solve run).run u a).nat 4 = answer h r ⟨i,hi⟩ := by
  let _ := order e
  let _ : ScanOrder L := ⟨_, f⟩
  let g := (ConcreteEngine.engine X h.hk).batched D Ω v h.hk
  have hn := h.hnm.trans_eq h.hm
  have hl := h.hm.symm.trans_le h.hmk
  have hs := h.metric.sites_le
  have sites : ArrayLabelRead.Sites u b v :=
    ArrayLabelRead.sites_of_context h.metric (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨batchBound, selBound, _⟩ := bounds hb run
  obtain ⟨batch, plan, data⟩ := ArrayBatch.batch_spec h ok batchBound st.basic
    st.reset st.count st.prepare st.finish hi idx old.marks old.plan
  obtain ⟨head, time, pass, row, site⟩ := header_spec h hu hb st draw hi
    ((batch.effect.namedN 0 (by decide)).trans idx)
  have ready := ArrayPoolProgram.vector_keep head.effect (by decide) (by decide)
    (vector_le hs) data
  have pre := batch.trans (head.weaken le_rfl (by decide) (by decide))
  have prior := old.selected
  have retained :=
    let _ := (SampleTree.H D Ω).leafMetric
    ArraySelected.Holds.through prior hs hl pre.effect
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨chosen, state, result⟩ := ArraySelected.command_spec h.raw g v Prod.fst r y
    selBound h.hm hl hi hn sites time pass row site ready retained
  have sel : Watch.Spec (Q u.k) u b 1 {4,7,8,9,10,11,12,13,14,15} ∅
      ((header run).run u ((ArrayBatch.batch solve run).run u a)) ArraySelected.command :=
    ⟨chosen, st.selected _⟩
  have spec : Watch.Spec (Q u.k) u b 1 {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}
      {0,1} a (cycle solve run) :=
    (batch.seq (head.seq sel)).weaken le_rfl (by decide) (by decide)
  have next := ArrayPoolProgram.plan_keep chosen.effect (by decide)
    (ArrayPoolProgram.plan_keep head.effect (by decide) plan)
  refine ⟨spec, ⟨h.marks_keep old.marks spec.effect, ?_, hi.trans_le hn, ?_⟩, ?_⟩
  · rw [cycle, Stmt.run, Stmt.run]
    exact next
  · rw [cycle, Stmt.run, Stmt.run]
    exact state
  · rw [cycle, Stmt.run, Stmt.run]
    exact result

end OnlineMetricMatching.PathAllocation.ArrayRowCycle
