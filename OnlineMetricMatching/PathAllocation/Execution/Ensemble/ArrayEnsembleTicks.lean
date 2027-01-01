module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleInsert
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTransfer
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPoolProgram

/-!
# One ensemble request in the service arrays

After inserting the token, scan the residual batch for the first nonzero
entry at every tick. The loop invariant in `ticks_spec` identifies the final
state by completing the unexecuted suffix. Even if the batch runs out,
the site defaults to the request and the decrement saturates at zero.
`request_spec` requires neither a batch total nor validity of the counts.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleTicks

open LocalArrays ArrayLayout ArrayEnsembleFrame
open ArrayRows (Named NatExpr reg)
open ArraySites (Reads)
open ArrayPool (ServiceData)
open ArrayPoolProgram (vector_keep)
open ArrayEnsembleTests (order L)
open ArrayEnsembleInsert (rowCount)
open scoped Classical

/-- Return the request index if all batch entries are zero. -/
def destination : NatExpr :=
  ArrayFirst.first (reg 6) (reg 3)
    (Expr.ifLE (lookup ℕ 4 Expr.idx) (Expr.lit 0) (Expr.lit 0) (Expr.lit 1))

/-- Only the selected entry of the batch changes. -/
def decrement : Stmt := (lookup ℕ 4 (reg 9)).pred.store 24 (offset 4 (reg 9))

/-- Save the destination across the write and pass it to the transfer. -/
def tick : Stmt :=
  .seq (destination.assign 24 9) (.seq decrement ArrayEnsembleTransfer.transfer)

/-- Use the same loop length as insertion, independently of the demand. -/
def ticks : Stmt := rowCount.traverse 24 8 tick

/-- One insertion followed by all the transfers of the physical batch. -/
def command : Stmt := .seq ArrayEnsembleInsert.insert ticks

/-- The scan and the store have fixed scratch space above the named slots. -/
def scratch := 2*(24 + destination.extra) +
  2*(24 + (offset 4 (reg 9)).address.space (lookup ℕ 4 (reg 9)).pred)

/-- Include the transfer budget, which covers the successor of the split height. -/
def budget (k : ℕ) :=
  ArrayEnsembleInsert.budget k + ArrayEnsembleTransfer.budget k + scratch

/-- A uniform polynomial bounds the full request. -/
theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArrayEnsembleInsert.budget_poly ArrayEnsembleTransfer.budget_poly) (.const scratch)

private theorem bounds {k b : ℕ} (hb : budget k ≤ b) :
    ArrayEnsembleInsert.budget k ≤ b ∧ ArrayEnsembleTransfer.budget k ≤ b ∧
    2*(24 + destination.extra) ≤ b ∧
    2*(24 + (offset 4 (reg 9)).address.space (lookup ℕ 4 (reg 9)).pred) ≤ b := by
  unfold budget scratch at hb
  omega

variable {u : Input} {m : Mem} {b n : ℕ} {X : Type} [Fintype X]
  {e : Fin (Fintype.card X) ≃ X} {δ : SiteMetric X} {run : Fin 2}
  {Ω : Tape X (topLevel u.k + 1)} {r : Fin (D u.k)}
  {x d : X} {demand : X → ℕ} {st : EnsembleScript.State (D u.k) X (n+1)}

local notation "T" => SampleTree.H (n := topLevel u.k) δ Ω
local notation "A" => L e δ Ω

private theorem destination_spec (p : @Params u m X (order e) n run r)
    (hb : budget u.k ≤ b) (hx : Named 24 m 3 (e.symm x).val)
    (data : ServiceData m b (base u.k 4) e demand) :
    letI := order e
    Reads u m () 24 b destination
      (e.symm (EnsembleScript.first x fun y ↦ y ∈ Finset.univ ∧ demand y ≠ 0)).val := by
  let _ := order e
  have layout := ArrayEnsembleInsert.layout_le (bounds hb).1
  have space := vector_le p.sites_le
  have fit := p.fits layout
  unfold destination
  refine ArrayFirst.first_spec x (fun y ↦ y ∈ Finset.univ ∧ demand y ≠ 0)
    p.count.read fit.count hx.read ?_
  intro y
  have read : Reads u m (Γ := Scope.empty.indexed) ((), (e.symm y).val) 24 b
      (lookup ℕ 4 Expr.idx) (demand y) := by
    have h := lookup_spec (p.pos.trans p.sites_le) layout ℕ (i := 4) (by decide)
      (s := 24) (Γ := Scope.empty.indexed) (v := ((), (e.symm y).val))
      (x := Expr.idx) ⟨trivial, rfl⟩ ((e.symm y).isLt.trans_le space) (a := m)
    exact ⟨h.ok, h.eval.trans (data.cells y)⟩
  refine ⟨⟨read.ok, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun _ ↦ fit.one⟩, ?_⟩
  change (if (lookup ℕ 4 (Expr.idx (Γ := Scope.empty))).eval u m
    ((), (e.symm y).val) ≤ 0 then 0 else 1) = _
  rw [read.eval]
  simp only [Nat.le_zero, Finset.mem_univ, true_and, ne_eq, ite_not]

private theorem decrement_spec (p : @Params u m X (order e) n run r)
    (hb : budget u.k ≤ b) (hd : Named 24 m 9 (e.symm d).val)
    (data : ServiceData m b (base u.k 4) e demand) :
    Runs u b 24 {4} ∅ m decrement ∧
      ServiceData (decrement.run u m) b (base u.k 4) e
        (fun y ↦ demand y - if y = d then 1 else 0) := by
  let _ := order e
  have hk := p.pos.trans p.sites_le
  have layout := ArrayEnsembleInsert.layout_le (bounds hb).1
  have lt := (e.symm d).isLt.trans_le (vector_le p.sites_le)
  have addr := offset_spec hk layout (x := reg 9) (i := 4) (by decide) hd.read lt
  have old := lookup_spec hk layout ℕ (x := reg 9) (i := 4) (by decide) hd.read lt
  have val : Reads u m () 24 b (lookup ℕ 4 (reg 9)).pred (demand d - 1) :=
    ⟨⟨old.ok, trivial⟩, congrArg (· - 1) (old.eval.trans (data.cells d))⟩
  obtain ⟨safe, f⟩ := (lookup ℕ 4 (reg 9)).pred.store_spec (offset 4 (reg 9)) val.ok addr.ok
    (by rw [addr.eval]; exact address_le layout (by decide) lt) (bounds hb).2.2.2
  rw [addr.eval, val.eval] at f
  refine ⟨⟨safe, Effect.of_storeN f le_rfl lt⟩, data.room, ?_⟩
  intro y
  by_cases same : y = d
  · subst y
    rw [ite_eq_left rfl]
    exact (f.entry_eq ℕ _).trans (Bank.same ..)
  rw [ite_eq_right same, Nat.sub_zero]
  have ne : base u.k 4 + (e.symm y).val ≠ base u.k 4 + (e.symm d).val := by
    exact fun h ↦ same (e.symm.injective (Fin.ext (Nat.add_left_cancel h)))
  exact (Runs.store_away f ne).trans (data.cells y)

variable (c : ArrayRaw.Context u b e δ run Ω)
  (p : @Params u m X (order e) n run r)

include c p

/-- One tick consumes at most one unit. Slot eight survives the whole body. -/
theorem tick_spec (rep : @Rep u m X (order e) (n+1) st) (hb : budget u.k ≤ b)
    (hx : Named 24 m 3 (e.symm x).val) (data : ServiceData m b (base u.k 4) e demand) :
    letI := (T).leafMetric
    letI := order e
    let d := EnsembleScript.first x fun y ↦ y ∈ Finset.univ ∧ demand y ≠ 0
    Runs u b 9 {4,7,8} ∅ m tick ∧
      ServiceData (tick.run u m) b (base u.k 4) e
        (fun y ↦ demand y - if y = d then 1 else 0) ∧
      Rep u (tick.run u m) (EnsembleScript.transfer A r x d st) := by
  let _ := (T).leafMetric
  let _ := order e
  let d := EnsembleScript.first x fun y ↦ y ∈ Finset.univ ∧ demand y ≠ 0
  have space := vector_le p.sites_le
  obtain ⟨w, value⟩ := Runs.assign (j := 9) le_rfl (by decide)
    (destination_spec p hb hx data) (bounds hb).2.2.1
  have hd : Named 24 ((destination.assign 24 9).run u m) 9 (e.symm d).val :=
    ⟨by decide, value⟩
  obtain ⟨z, rest⟩ := decrement_spec (p.through w.effect (by decide)) hb hd
    (vector_keep w.effect (by decide) (by decide) space data)
  have both := w.seq (z.weaken (by decide : 9 ≤ 24) le_rfl le_rfl)
  have current := Rep.through rep both.effect (by decide) (by decide) p.len_le p.sites_le
  obtain ⟨t, post⟩ := ArrayEnsembleTransfer.transfer_spec c
    (p.through both.effect (by decide)) current (bounds hb).2.1
    (named_through hx both.effect (by decide)) (named_through hd z.effect (by decide))
  have step := w.seq ((z.weaken (by decide : 9 ≤ 24) le_rfl le_rfl).seq t)
  have residual := vector_keep t.effect (by decide) (by decide) space rest
  exact ⟨step.weaken le_rfl (by decide) (by decide), residual, post⟩

/-- Iterate over the row count, completing the script even on a short batch. -/
theorem ticks_spec (rep : @Rep u m X (order e) (n+1) st) (hb : budget u.k ≤ b)
    (hx : Named 24 m 3 (e.symm x).val) (data : ServiceData m b (base u.k 4) e demand) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 8 {4,7,8} ∅ m ticks ∧
      Rep u (ticks.run u m) (EnsembleScript.ticks A r x (D u.k) demand st) := by
  let _ := (T).leafMetric
  let _ := order e
  have lit := ArrayEnsembleInsert.scratch_le (bounds hb).1
  have fit := p.fits (ArrayEnsembleInsert.layout_le (bounds hb).1)
  have input : ArrayControls.Fits Expr.k u m (Γ := Scope.empty) () 24 b :=
    ⟨p.pos.trans p.sites_le, fun _ ↦ trivial⟩
  have count : ArrayControls.Fits rowCount u m (Γ := Scope.empty) () 24 b :=
    (input.pow (by decide) (by omega)).mul (input.pow (by decide) (by omega))
  have read : Reads u m () 24 b rowCount (D u.k) := ⟨count.safe fit.height, rfl⟩
  let I := fun j y ↦ ∃ v t, ServiceData y b (base u.k 4) e v ∧ Rep u y t ∧
    EnsembleScript.ticks A r x (D u.k-j) v t = EnsembleScript.ticks A r x (D u.k) demand st
  have space := vector_le p.sites_le
  suffices done : Runs u b 8 {4,7,8} ∅ m ticks ∧ I (D u.k) (ticks.run u m) ∧
      (ticks.run u m).nat (2*8) = D u.k by
    obtain ⟨run, ⟨_, _, _, post, eq⟩, _⟩ := done
    rw [Nat.sub_self, EnsembleScript.ticks] at eq
    exact ⟨run, eq ▸ post⟩
  refine Runs.traverse (body := tick) (by decide) read fit.height
    (le_trans (by decide) lit) I ?_ ?_
  · intro y f _
    have keep : Effect u.k 8 ∅ ∅ m (y.putN (2*8) 0) :=
      (Effect.of_frame f (by decide : 8 ≤ 24)).trans (Effect.of_frame (Frame.putN y 8 0) le_rfl)
    exact ⟨demand, st, vector_keep keep (by decide) (by decide) space data,
      Rep.through rep keep (by decide) (by decide) p.len_le p.sites_le, rfl⟩
  · rintro j hj y idx ⟨v, t, batch, current, eq⟩ eff
    obtain ⟨w, rest, post⟩ := tick_spec c (p.through eff le_rfl) current hb
      (named_through hx eff (by decide)) batch
    have keep : Effect u.k 8 ∅ ∅ (tick.run u y) ((tick.run u y).putN (2*8) (j+1)) :=
      Effect.of_frame (Frame.putN _ 8 _) le_rfl
    refine ⟨w.weaken (by decide) le_rfl le_rfl, (w.effect.namedN 8 (by decide)).trans idx,
      _, _, vector_keep keep (by decide) (by decide) space rest,
      Rep.through post keep (by decide) (by decide) p.len_le p.sites_le, ?_⟩
    rw [show D u.k-j = D u.k-(j+1)+1 by omega, EnsembleScript.ticks] at eq
    exact eq

/-- Insert once and execute the request. Both pass records, the plan, and
all label tables survive. The new token vector has length `n+1`. -/
theorem request_spec {old : EnsembleScript.State (D u.k) X n}
    (rep : @Rep u m X (order e) n old) (hb : budget u.k ≤ b)
    (hx : Named 24 m 3 (e.symm x).val) (data : ServiceData m b (base u.k 4) e demand) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 8 {4,7,8,15} ∅ m command ∧
      Rep u (command.run u m) (EnsembleScript.request A r x demand old) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨w, inserted⟩ := ArrayEnsembleInsert.insert_spec (a := x) p.len_le p.sites_le
    (bounds hb).1 p.time.2 hx.2 p.rows.2 p.count.2 p.len.2 rep
  obtain ⟨z, post⟩ := ticks_spec c (p.through w.effect le_rfl) inserted hb
    (named_through hx w.effect (by decide))
    (vector_keep w.effect (by decide) (by decide) (vector_le p.sites_le) data)
  exact ⟨(w.seq z).weaken le_rfl (by decide) (by decide), post⟩

end OnlineMetricMatching.PathAllocation.ArrayEnsembleTicks
