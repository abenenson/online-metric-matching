module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArraySelectedCore

/-!
# Integral service at a chronological prefix

`command_spec` consumes the physical batch for the current arrival. The
label program reads the tokens left by the final tick and the old label
pair. Its answer is the label in the same selected row at any admissible
later horizon. The caller can store that answer after the command returns.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySelected

open LocalArrays ArrayLayout ArrayEnsembleFrame ScanOrder
open ArrayRows (Named)
open ArrayEnsembleTests (order)
open Transport (newest batch)

variable {X Y L : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype L] [ScanOrder L] [DecidableEq L]
  {u : Input} {a : Mem} {n m b : ℕ} {run : Fin 2}
  {e : Fin (Fintype.card X) ≃ X} {δ : SiteMetric X} {Ω : Tape X (topLevel u.k + 1)}

local notation "T" => SampleTree.H (n := topLevel u.k) δ Ω
local notation "H" => ArrayEnsembleTests.L e δ Ω

/-- Serve the next arrival and retain both the ensemble state and the label pair.
Only the batch and the natural tables in slices 7 through 15 may be changed.
The answer in slot 2 is indexed in the caller's copy order. -/
theorem command_spec (c : ArrayRaw.Context u b e δ run Ω)
    (g : BatchedGame X Y (u.k^24) (u.k^8)) (v : L → X) (loc : Y → X)
    (r : Fin (D u.k)) (y : ℕ → Y) (hb : budget u.k ≤ b)
    (copies : u.m = size (α := L)) (hl : size (α := L) ≤ u.k)
    (hn : n < m) (hm : m ≤ Fintype.card L)
    (sites : letI := order e
             ArrayLabelRead.Sites u b v)
    (time : Named 24 a 0 n) (pass : Named 24 a 1 run.val) (row : Named 24 a 2 r.val)
    (site : Named 24 a 3 (e.symm (loc (y n))).val)
    (data : letI := order e
            ArrayPool.ServiceData a b (base u.k 4) e (batch (u.k^8) (g.trace v y).physical n))
    (old : letI := (T).leafMetric
           letI := order e
           Holds u a (g.policy v loc) H r y (hn.le.trans hm)) :
    letI := (T).leafMetric
    letI := order e
    let P := g.policy v loc
    Runs u b 1 {4,7,8,9,10,11,12,13,14,15} ∅ a command ∧
      Holds u (command.run u a) P H r y (hn.trans_le hm) ∧
      (command.run u a).nat 4 =
        (index ((P.row H r).run (newest m y) hm (Fin.rev ⟨n, hn⟩))).val := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨ticks, label, _, layout⟩ := bounds hb
  have nl : n+1 ≤ size (α := L) := (hn.trans_le hm).trans_eq (size_eq_card L).symm
  have nk := nl.trans hl
  have ns := Nat.le_of_succ_le nk
  obtain ⟨w, p⟩ := setup_spec (X := X) layout nk Fintype.card_pos c.sites_le
    (fun _ ↦ c.count) time pass row
  have ready := old.through c.sites_le hl w.effect (by decide) (by decide)
    (by decide) (by decide)
  have demand := ArrayPoolProgram.vector_keep w.effect (by decide) (by decide)
    (vector_le c.sites_le) data
  obtain ⟨t, routed⟩ := ArrayEnsembleTicks.request_spec c p ready.1 ticks
    (named_through site w.effect (by decide)) demand
  have labels := ready.2.through ns hl t.effect (by decide) (by decide)
  let d : L := index.symm ⟨0, (Nat.succ_pos n).trans_le nl⟩
  have first : (index d).val = 0 := by simp [d]
  have clock := named_through p.time t.effect (by decide)
  obtain ⟨z, pair, answer⟩ := ArrayLabelProgram.command_spec label copies hl
    (nl.trans_eq copies.symm) clock.2 sites routed.tokens labels first
  have update := EnsembleAction.update_final g v loc H r y hn hm d
  rw [update] at pair answer
  rw [EnsembleAction.request_newest g v loc H r y (hn.trans_le hm)] at routed
  have kept := Rep.through routed z.effect (by decide) (by decide) nk c.sites_le
  have last := (t.weaken (by decide : 1 ≤ 8) le_rfl le_rfl).seq z
  exact ⟨((w.weaken (by decide : 1 ≤ 4) le_rfl le_rfl).seq last).weaken
    le_rfl (by decide) (by decide), ⟨kept, pair⟩, answer⟩

end OnlineMetricMatching.PathAllocation.ArraySelected
