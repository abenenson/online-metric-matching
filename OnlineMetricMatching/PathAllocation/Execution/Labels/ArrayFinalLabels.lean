module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayFinalLabelsPack
public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayFinalLabelsReplay

/-!
# Final physical labels for an arbitrary virtual rule

Apply `spec p d hn hk hb answers` to the state left by the virtual computation.
The result slice starts at eight and has length `u.n`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFinalLabels

open LocalArrays RunningTime RunningTime.RAM RunningTime.Doubling

/-- Fixed program, independent of the rule, component and tape. -/
def cmd : Stmt := .seq replay pack

/-- Room for the copy metric, two odd slices and expression temporaries. -/
def budget (k : ℕ) : ℕ := k*k + 4*k + 128

theorem budget_poly : Poly budget :=
  ((Poly.input.mul Poly.input).add ((Poly.const 4).mul Poly.input)).add (.const 128)

theorem spec {S X : Type} [Fintype S] [MetricSpace X] {v : S → X}
    {f : S ≃ Fin (Fintype.card S)} {k T n : ℕ} {ω : Tape T} {x : Fin n → X}
    {u : Input} {a : Mem} {b : ℕ} (p : Rule X S) (d : u.Describes v f k ω x)
    (hn : n ≤ Fintype.card S) (hk : Fintype.card S ≤ k) (hb : budget k ≤ b)
    (answers : ∀ i : Fin n, a.nat (2*(8+i.rev.val)+1) = (f (p.run x hn i)).val) :
    cmd.Safe u b a ∧ ∀ i : Fin n, (cmd.run u a).nat (8+i.rev.val) =
      (f ((TapePolicy.repair v f p).run x hn i)).val := by
  unfold budget at hb
  have h : Room u b :=
    ⟨by rwa [d.rows, d.copies], by rwa [d.copies, d.size],
      by rw [d.size]; omega, by rw [d.size, ArraySites.budget]; omega⟩
  have geom : ArraySites.Describes u v f := ⟨d.copies, h.copies, d.metric⟩
  obtain ⟨safe, repaired⟩ := replay_spec (m := a) h (by omega) geom p x hn d.rows
    d.requests answers
  have len := h.rows.trans h.copies
  have addr := h.addr
  obtain ⟨ok, packed⟩ := pack_spec (u := u) (b := b) (replay.run u a) (by omega)
  rw [cmd, Stmt.Safe, Stmt.run]
  exact ⟨⟨safe, ok⟩, fun i ↦ (packed _ (i.rev.isLt.trans_eq d.rows.symm)).trans (repaired i)⟩

theorem correct : Correct cmd budget := by
  intro S X _ _ v f k T n ω x u a b
  exact spec

end OnlineMetricMatching.PathAllocation.ArrayFinalLabels
