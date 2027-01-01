module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgramLoops

/-!
# One pass in chronological order at a fixed level

`arrival_spec` records the chosen cut before writing any flags. `oneLevel_spec`
initializes the flags and applies the arrival rule to all rows.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkProgram

open LocalArrays
open ArraySites (Reads)
open TwoPass

variable {X : Type} [MetricSpace X] [Nonempty X] {n b : ℕ} {u : Input}
  (E : Env X n u b) {m : Mem} {F : Fin n → ℕ} {Y : Fin n → ℝ}
  {l q : ℕ} {t j : Fin n}

/-- Effect of one level on the maxima. -/
def Env.advance (l : ℕ) (Y : Fin n → ℝ) (t : Fin n) :=
  if t.val ∈ E.batch l t.val then max (Y t) (threshold u.k l) else Y t

/-- A one-row version of the availability test, used to compare two snapshots. -/
def bit (used near : ℕ) (cost d : ℝ) : ℕ :=
  if 1 ≤ used then 0 else if 1 ≤ near then
    (if cost ≤ (↑(0 : ℕ) : ℝ) then 0 else if d ≤ cost then 0 else 1) else 0

theorem bit_eq (u : Input) (m : Mem) (j : ℕ) :
    (ArrayMarkTrial.available operands).eval u m ((), j) =
      bit (operands.spent.eval u m ((), j)) (operands.near.eval u m ((), j))
        (operands.cost.eval u m ((), j)) (operands.d.eval u m ()) := rfl

/-- Only the old value of this particular flag has to survive until its turn. -/
theorem same_bit (h : Tables E m F Y) (hl : l ≤ markTop u.k) (reg : m.nat 0 = l)
    (ht : m.nat 2 = t.val) (idx : m.nat 6 = j.val) (hj : j.val < t.val)
    (old : F j = E.bits l t.val j) {z : Mem} (orig : E.trial z l t) :
    Reads u m () 4 b (atCursor (ArrayMarkTrial.available operands))
      ((ArrayMarkTrial.available operands).eval u z ((), j.val)) := by
  obtain ⟨s, r, c⟩ := candidate E h hl reg ht j
  have d : Reads u m () 4 b operands.d (threshold u.k l) :=
    scale_read E hl reg (p := 10) (by decide)
  have one : 1 ≤ b := by have := room E; omega
  have zero := Nat.zero_le b
  refine ⟨⟨show 3 < 4 by decide, ?_⟩, ?_⟩
  · rw [idx]
    exact ⟨one, s.ok, fun _ ↦ zero, fun _ ↦ ⟨one, r.ok, fun _ ↦
      ⟨c.ok, ⟨zero, trivial⟩, fun _ ↦ zero, fun _ ↦
        ⟨d.ok, c.ok, fun _ ↦ zero, fun _ ↦ one⟩⟩, fun _ ↦ zero⟩⟩
  change (ArrayMarkTrial.available operands).eval u m ((), m.nat 6) = _
  erw [idx, bit_eq, bit_eq, s.eval, r.eval, c.eval, d.eval, old, orig.spent _ hj,
    orig.near _ hj, orig.cost _ hj, orig.threshold]
  simp only [Env.lengths, Env.points, markPad_val, Env.bits]

private theorem update_bit (old fresh : ℕ) (t j q : ℕ) (used taken : Prop)
    [Decidable used] [Decidable taken] (le : j ≤ t)
    (before : old = if used then 1 else 0) (bound : fresh ≤ 1)
    (self : j = t → (taken ↔ q ≤ t))
    (prev : j < t → (taken ↔ q ≤ t ∧ j < q ∧ fresh = 1)) :
    (if q ≤ t then (if t ≤ j then 1 else
      if j + 1 ≤ q then (if old ≤ fresh then fresh else old) else old) else old) =
        if used ∨ taken then 1 else 0 := by
  rcases le.eq_or_lt with eq | lt
  · have := self eq
    grind
  have := prev lt
  grind

theorem newFlag_read (h : Tables E m F Y) (hl : l ≤ markTop u.k) (reg : m.nat 0 = l)
    (ht : m.nat 2 = t.val) (idx : m.nat 6 = j.val) (hj : j.val ≤ t.val)
    (old : F j = E.bits l t.val j) (hc : m.nat 4 = q) (dec : Decision E l t q) :
    Reads u m () 4 b newFlag (E.bits l (t.val+1) j) := by
  have cur : Reads u m () 4 b cursor j.val := ⟨show 3 < 4 by decide, idx⟩
  have tm : Reads u m () 4 b time t.val := ⟨show 1 < 4 by decide, ht⟩
  have saved : Reads u m () 4 b cut q := ⟨show 2 < 4 by decide, hc⟩
  have prev : Reads u m () 4 b oldFlag (F j) := bit_read E h cur
  obtain ⟨z, orig, rfl⟩ := dec
  have a := same_bit E h hl reg ht idx (j := j) (t := t)
  have one : 1 ≤ b := by have := room E; omega
  constructor
  · refine ⟨saved.ok, tm.ok, fun _ ↦ ⟨tm.ok, cur.ok, fun _ ↦ one, fun ne ↦
      ⟨⟨cur.ok, trivial⟩, saved.ok, fun _ ↦ ?_, fun _ ↦ prev.ok⟩⟩, fun _ ↦ prev.ok⟩
    rw [tm.eval, cur.eval] at ne
    have fresh := (a (lt_of_not_ge ne) old orig).ok
    exact ⟨prev.ok, fresh, fun _ ↦ fresh, fun _ ↦ prev.ok⟩
  let v := (atCursor (ArrayMarkTrial.available operands)).eval u m ()
  change (if cut.eval u m () ≤ time.eval u m () then
    (if time.eval u m () ≤ cursor.eval u m () then 1 else
      if cursor.eval u m () + 1 ≤ cut.eval u m () then
        (if oldFlag.eval u m () ≤ v then v else oldFlag.eval u m ()) else oldFlag.eval u m ())
    else oldFlag.eval u m ()) = _
  simp only [saved.eval, tm.eval, cur.eval, prev.eval, Env.bits, Env.used, MarkScan.spent_succ,
    Finset.mem_union]
  refine update_bit _ _ _ _ _ _ _ hj old ?_ ?_ ?_
  · change (ArrayMarkTrial.available operands).eval u m ((), m.nat 6) ≤ 1
    rw [bit_eq, bit]
    split_ifs <;> decide
  · intro eq
    rw [eq]
    exact ArrayMarkTrial.mem_takeRows_self operands orig
  intro lt
  have eq : v = _ := (a lt old orig).eval
  rw [eq]
  exact ArrayMarkTrial.mem_takeRows_earlier operands orig lt

theorem spend_spec (h : Tables E m (E.bits l t.val) Y) (hl : l ≤ markTop u.k)
    (reg : m.nat 0 = l) (ht : m.nat 2 = t.val) (hc : m.nat 4 = q) (d : Decision E l t q) :
    spend.Safe u b m ∧ Keep 3 m (spend.run u m) ∧
      Tables E (spend.run u m) (E.bits l (t.val+1)) Y := by
  have len : Reads u m () 4 b time.succ (t.val+1) :=
    ⟨⟨show 1 < 4 by decide, trivial⟩, congrArg Nat.succ ht⟩
  refine flagSweep E h _ newFlag time.succ len t.isLt (by unfold scratchSize; omega)
    (by unfold scratchSize; omega) ?_ ?_
  · intro i hi
    have no : i.val ∉ E.batch l t.val := by
      intro mem
      have pos : 0 ≤ radius u.k l := by unfold radius; rw [K₀_eq_clog]; positivity
      rcases (MarkScan.member E.points E.lengths _ _ pos mem).2.2.2.2 with e | g
      · omega
      have := g.1
      omega
    unfold Env.batch at no
    by_cases mem : i.val ∈ E.used l t.val <;> unfold Env.used at mem <;>
      simp [Env.bits, Env.used, MarkScan.spent_succ, no, mem]
  intro j hj a idx k tab
  exact newFlag_read E tab hl ((k 0 (by decide)).trans reg) ((k 1 (by decide)).trans ht)
    idx (Nat.le_of_lt_succ hj) (by simp [mix]) ((k 2 (by decide)).trans hc) d

theorem raise_read (h : Tables E m F Y) (hl : l ≤ markTop u.k) (reg : m.nat 0 = l)
    (ht : m.nat 2 = t.val) (hc : m.nat 4 = q) (d : Decision E l t q) :
    Reads u m () 4 b raiseScore (E.advance l Y t) := by
  have old := old_read E h ht
  have mass := scale_read E hl reg (p := 10) (by decide)
  refine ⟨⟨show 2 < 4 by decide, show 1 < 4 by decide, fun _ ↦
    ⟨old.ok, mass.ok, fun _ ↦ mass.ok, fun _ ↦ old.ok⟩, fun _ ↦ old.ok⟩, ?_⟩
  change (if m.nat 4 ≤ m.nat 2 then (if oldScore.eval u m () ≤ (scale 10).eval u m ()
    then (scale 10).eval u m () else oldScore.eval u m ()) else oldScore.eval u m ()) = _
  simp only [hc, ht, old.eval, mass.eval, Env.advance, self_iff E d, max_def, threshold]

/-- Saving the cut consumes no table cells and leaves level and time intact. -/
theorem save_spec (h : Tables E m (E.bits l t.val) Y) (hl : l ≤ markTop u.k)
    (reg : m.nat 0 = l) (ht : m.nat 2 = t.val) :
    save.Safe u b m ∧ Keep 2 m (save.run u m) ∧
      Tables E (save.run u m) (E.bits l t.val) Y ∧ Decision E l t ((save.run u m).nat 4) := by
  obtain ⟨safe, model⟩ := snapshot E h hl reg ht
  obtain ⟨hs, hf⟩ := (ArrayMarkTrial.chosen operands).assign_spec (by decide : 2 < 4)
    (ArrayMarkTrial.chosen_ok operands safe) (scratch E (by unfold scratchSize; omega))
  let val := (ArrayMarkTrial.chosen operands).eval u m ()
  change Frame 4 _ (m.putN 4 val) _ at hf
  have p := Frame.putN m 2 val
  have eq : (save.run u m).nat 4 = val :=
    (keep_frame hf 2 (by decide)).trans (by simp [Mem.putN])
  exact ⟨hs, (keep_frame p).trans ((keep_frame hf).lower (by decide)),
    (h.frame p).frame hf, m, model, eq.symm⟩

/-- The score and the spent set advance together from the saved decision. -/
theorem arrival_spec (h : Tables E m (E.bits l t.val) Y) (hl : l ≤ markTop u.k)
    (reg : m.nat 0 = l) (ht : m.nat 2 = t.val) :
    arrival.Safe u b m ∧ Keep 2 m (arrival.run u m) ∧
      Tables E (arrival.run u m) (E.bits l (t.val+1))
        (Function.update Y t (E.advance l Y t)) := by
  obtain ⟨hs, k, tab, d⟩ := save_spec E h hl reg ht
  have l' := (k 0 (by decide)).trans reg
  have t' := (k 1 (by decide)).trans ht
  obtain ⟨hw, g, next⟩ := writeScore E tab t' (raise_read E tab hl l' t' rfl d)
    (by unfold scratchSize; omega)
  obtain ⟨hp, f, out⟩ := spend_spec E next hl ((g 0 (by decide)).trans l')
    ((g 1 (by decide)).trans t') (g 2 (by decide)) d
  rw [arrival, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run]
  exact ⟨⟨hs, hw, hp⟩, (k.trans (g.lower (by decide))).trans (f.lower (by decide)), out⟩

/-- Reset all flags, even when entering a level with arbitrary old contents. -/
theorem reset_spec (h : Tables E m F Y) (l : ℕ) :
    reset.Safe u b m ∧ Keep 3 m (reset.run u m) ∧
      Tables E (reset.run u m) (E.bits l 0) Y := by
  refine flagSweep E h _ (.lit 0) Expr.n (n_read E) le_rfl (by unfold scratchSize; omega)
    (by unfold scratchSize; omega) (fun i hi ↦ (i.isLt.not_ge hi).elim) ?_
  intro t _ a _ _ _
  refine ⟨Nat.zero_le _, ?_⟩
  change 0 = E.bits l 0 t
  simp [Env.bits, Env.used, MarkScan.spent]

/-- Run a fresh spending scan, accumulating one entry in the maximum per arrival. -/
theorem oneLevel_spec (h : Tables E m F Y) (hl : l ≤ markTop u.k) (reg : m.nat 0 = l) :
    oneLevel.Safe u b m ∧ Keep 1 m (oneLevel.run u m) ∧
      Tables E (oneLevel.run u m) (E.bits l n) (E.advance l Y) := by
  obtain ⟨hr, k, tab⟩ := reset_spec E h l
  let I := fun (p : ℕ) (a : Mem) ↦ a.nat 0 = l ∧
    Tables E a (E.bits l p) (mix Y (E.advance l Y) p)
  have init : I 0 (reset.run u m) :=
    ⟨(k 0 (by decide)).trans reg, by rw [mix_zero]; exact tab⟩
  have step : ∀ p < n, ∀ a : Mem, a.nat (2*1) = p → I p a →
      arrival.Safe u b a ∧ Keep 2 a (arrival.run u a) ∧ I (p+1) (arrival.run u a) := by
    rintro p hp a idx ⟨reg', rep⟩
    let t : Fin n := ⟨p, hp⟩
    obtain ⟨hs, g, out⟩ := arrival_spec E (t := t) rep hl reg' idx
    have eq : E.advance l (mix Y (E.advance l Y) p) t = E.advance l Y t := by
      simp [Env.advance, mix, t]
    rw [eq, mix_step Y (E.advance l Y) t] at out
    exact ⟨hs, g, (g 0 (by decide)).trans reg', out⟩
  obtain ⟨hs, hk, _, out⟩ := traverse (by decide : 1 < 4) (n_read E) (n_le E)
    (scratch E (by unfold scratchSize; omega)) I
    (fun h f ↦ ⟨(keep_frame f 0 (by decide)).trans h.1, h.2.frame f⟩) init step
  rw [mix_end] at out
  rw [oneLevel, Stmt.Safe, Stmt.run]
  exact ⟨⟨hr, hs⟩, (k.lower (by decide)).trans hk, out⟩

end OnlineMetricMatching.PathAllocation.ArrayMarkProgram
