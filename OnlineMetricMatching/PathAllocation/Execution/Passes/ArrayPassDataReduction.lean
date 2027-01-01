module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassData

/-!
# From chronological execution to the sampled pass specification

`passes` uses the component tape to supply the hierarchy and ensemble row.
The two orderings of the marked requests agree by `BatchedGame.newest_pad`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPassData

open LocalArrays
open scoped Classical

/-- The hierarchy lookup bound already includes the site enumeration. -/
def budget (cost : ℕ → ℕ) (k : ℕ) : ℕ := cost k + ArrayRaw.budget k

theorem budget_poly {cost : ℕ → ℕ} (hc : RunningTime.RAM.Poly cost) :
    RunningTime.RAM.Poly (budget cost) :=
  hc.add ArrayRaw.budget_poly

/-- Instantiate the chronological interface on either draw of a component tape.
Padding is discarded before comparing the returned copy labels. -/
theorem passes {Q : ℕ → ScalarChecks} {pass : Fin 2 → Stmt} {cost : ℕ → ℕ}
    (exec : Executes Q pass cost) : ArrayPassSpec.Passes Q pass (budget cost) := by
  intro k T hk ht bounds X L _ _ _ _ v hv hm hs geom f D hd _ ω n x hn u d a b hb
    run marks valid read
  have size := d.size
  subst k
  have rawBound : ArrayRaw.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  have sites : ArraySites.budget u.k ≤ b :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans rawBound)
  have metric := ArrayPolicy.context hk v hv f D hs geom hd hn d sites
  let e := ArraySites.enum f hv
  have hx := (Fintype.card_le_of_surjective v hv).trans hs
  have levels := FiniteCoins.levels_le hk
  let sample := FiniteCoins.draw hk hx levels ht e ω run
  let Ω := SeedOrder.tape e sample.2
  have raw : ArrayRaw.Context u b e D run Ω :=
    ArrayRaw.context metric rawBound hk hx levels ht rfl d.cache run
  let r := Fin.cast (SamplePrimitive.rowCount u.k) sample.1
  have draw (m : Mem) :
      (ArrayDraw.ensemble (Γ := Scope.empty) (Expr.lit run.val)).eval u m () = r.val :=
    ArrayDraw.ensemble_eval hk hx levels ht e rfl d.cache run rfl
  let y := BatchedGame.pad (TwoPass.marked x marks) (Classical.arbitrary X, 0)
  have entry (j : Fin n) : y j.val = (x j.rev, marks j.rev) := by
    simp [y, BatchedGame.pad, TwoPass.marked]
  have table (j : ℕ) (hj : j < n) : (y j).2 = ArrayGameInput.markAt u a run j := by
    rw [entry ⟨j, hj⟩]
    simpa only [Fin.rev_rev] using read (Fin.rev ⟨j, hj⟩)
  have copies := d.copies
  have rows := d.rows
  let : MetricSpace X := rounded X hk
  have h : ArrayBatch.Inputs u b v f x e D run Ω y :=
    ⟨metric, raw, hd, hk, bounds, copies, copies.trans_le hs, rows,
      hn.trans_eq copies.symm, fun j hj ↦ congrArg Prod.fst (entry ⟨j, hj⟩), fun j hj ↦ by
        rw [entry ⟨j, hj⟩]
        exact valid (Fin.rev ⟨j, hj⟩)⟩
  obtain ⟨safe, checked, out⟩ := exec h (hm.trans_eq copies.symm) a
    ((Nat.le_add_right ..).trans hb) table r draw
  have back : Transport.newest n y = TwoPass.marked x marks := BatchedGame.newest_pad _ _
  rw [back] at out
  exact ⟨safe, checked, out⟩

end OnlineMetricMatching.PathAllocation.ArrayPassData
