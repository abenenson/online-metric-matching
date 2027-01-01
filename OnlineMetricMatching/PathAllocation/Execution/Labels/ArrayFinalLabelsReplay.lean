module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayFinalLabelsStep

/-!
# Chronological repair of a virtual transcript

Induction on the length of the supplied history follows the actual loop
iterations. The induction hypothesis covers an arbitrary prefix of the same
input arrays, with no restrictions on the remaining virtual answers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFinalLabels

open LocalArrays ArraySites TapePolicy
open LocalArrays.Expr (scalar)
open scoped Classical

variable {X S : Type} [Fintype S] [MetricSpace X] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {n b : ℕ} {p : Rule X S} {x : Fin n → X}
  {u : Input} {m w : Mem}

def install : Stmt :=
  Expr.m.traverse 3 0 ((scalar ℕ 0).store 3 (pos (scalar ℕ 0)))

/-- Slot one captures the count only until the loop starts. -/
def setup : Stmt :=
  .seq install (.seq (.setN (.direct 0) (.lit 0)) (.setN (.direct 2) .rows))

def serveNext : Stmt := .seq serve (.setN (.direct 0) (.succ 0))

def replay : Stmt := .seq setup (.loop 2 serveNext)

private structure Installed (u : Input) (m : Mem) (t : ℕ) (w : Mem) : Prop where
  table : ∀ l < u.k, cell w (8+l) = cell m (8+l)
  partners : ∀ r < t, cell w (8+u.k+r) = r

variable (h : Room u b) (hb : 128 ≤ b)

include h hb in
private theorem setup_spec (m : Mem) :
    setup.Safe u b m ∧ (setup.run u m).nat 0 = 0 ∧ (setup.run u m).nat 2 = u.n ∧
      Installed u m u.m (setup.run u m) := by
  have := h.addr
  have := h.copies
  have pair : install.Safe u b m ∧ Installed u m u.m (install.run u m) ∧
      (install.run u m).nat 0 = u.m := by
    apply Expr.traverse_spec (i := 0) (s := 3) (count := Expr.m)
      (body := (scalar ℕ 0).store 3 (pos (scalar ℕ 0))) (by decide) trivial
      (show u.m ≤ b by omega) (le_trans (by decide) hb) (Installed u m)
    · intro w g
      exact ⟨fun l _ ↦ (cell_put ..).trans (cell_frame g _), by simp⟩
    intro j hj w time inv
    change j < u.m at hj
    have idx : Reads u w (Γ := Scope.empty) () 3 b (scalar ℕ 0) j :=
      ⟨show 0 < 3 by decide, time⟩
    obtain ⟨safe, g⟩ := write_spec (pos_spec h idx hj) idx (by omega) (le_trans (by decide) hb)
    refine ⟨safe, (g.keep 0 (by decide)).trans time, ?_, ?_⟩
    · intro l hl
      rw [cell_put, g.data, ite_eq_right (by omega), inv.table l hl]
    intro r hr
    rw [cell_put, g.data]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | lt
    · rw [ite_eq_left rfl]
    rw [ite_eq_right (by omega), inv.partners r lt]
  have keep (l : ℕ) : cell (setup.run u m) l = cell (install.run u m) l := by
    change cell (((install.run u m).putN 0 0).putN 2 u.n) l = _
    exact (Function.update_of_ne (show 2*l+1 ≠ 2 by omega) u.n
      ((install.run u m).putN 0 0).nat).trans (cell_put ..)
  refine ⟨?_, ?_, ?_, fun l hl ↦ (keep _).trans (pair.2.1.table l hl),
    fun r hr ↦ (keep _).trans (pair.2.1.partners r hr)⟩
  · rw [setup, Stmt.Safe, Stmt.Safe, Stmt.Safe, Stmt.Safe]
    exact ⟨pair.1, ⟨Nat.zero_le _, Nat.zero_le _⟩, show 2 ≤ b by omega, trivial⟩
  · simp [setup, Stmt.run, Addr.get, N.eval, Mem.putN]
  simp [setup, Stmt.run, Addr.get, N.eval, Mem.putN]

private structure Processed (u : Input) (m w : Mem) (v : S → X)
    (f : S ≃ Fin (Fintype.card S)) (p : Rule X S) (x : Fin n → X)
    (hn : n ≤ Fintype.card S) : Prop where
  time : w.nat 0 = n
  future : ∀ l, n ≤ l → l < u.k → cell w (8+l) = cell m (8+l)
  past : ∀ i : Fin n, cell w (8+i.rev.val) = (f ((repair v f p).run x hn i)).val
  partners : Partners u w f (p.run x hn) (pairing v f p x hn)

variable (d : ArraySites.Describes u v f)

include d h hb in
private theorem process_push (y : X) (hn : n+1 ≤ Fintype.card S) (ht : n < u.n)
    (inv : Processed u m w v f p x (Nat.le_of_succ_le hn))
    (req : ∃ c, v c = y ∧ u.request n = (f c).val)
    (hv : cell m (8+n) = (f (p.run (push y x) hn 0)).val) :
    serveNext.Safe u b w ∧ Processed u m (serveNext.run u w) v f p (push y x) hn := by
  obtain ⟨c, rfl, hc⟩ := req
  let i := p.run (push (v c) x) hn 0
  have he : p.run (push (v c) x) hn = push i (p.run x (Nat.le_of_succ_le hn)) := by
    conv_rhs => rw [← p.past x (v c) hn, push, Fin.cons_self_tail]
  have hi : i ∈ free (p.run x (Nat.le_of_succ_le hn)) :=
    mem_free.mpr (inj_push.mp (he ▸ p.legal _ hn)).1
  have lt := ht.trans_le (h.rows.trans h.copies)
  obtain ⟨safe, g⟩ := serve_spec d h hb inv.partners ht inv.time hi
    ((inv.future n le_rfl lt).trans hv) hc
  rw [serveNext, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run, Addr.get, N.eval, g.time]
  refine ⟨⟨safe, Nat.zero_le _, Nat.zero_le _⟩, by simp [Mem.putN], ?_, ?_, ?_⟩
  · intro l hl bound
    rw [cell_put, g.answers l bound, ite_eq_right (by omega), inv.future l (by omega) bound]
  · intro r
    rw [cell_put, repair_push]
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.rev_zero, Fin.val_last, push, Fin.cons_zero]
      rw [g.answers n lt, ite_eq_left rfl]
    | succ r =>
      have hr := r.rev.isLt
      simp only [Fin.rev_succ, Fin.val_castSucc, push, Fin.cons_succ]
      rw [g.answers r.rev.val (by omega), ite_eq_right (by omega), inv.past]
  rw [pairing_push, he]
  exact g.partners.congr fun _ ↦ cell_put ..

include d h hb in
private theorem iterate_spec (start : w.nat 0 = 0) (init : Installed u m u.m w)
    (x : Fin n → X) (hn : n ≤ Fintype.card S) (len : n ≤ u.n)
    (requests : ∀ r, ∃ i, v i = x r ∧ u.request r.rev.val = (f i).val)
    (answers : ∀ r : Fin n, cell m (8+r.rev.val) = (f (p.run x hn r)).val) :
    (∀ j < n, serveNext.Safe u b ((serveNext.run u)^[j] w)) ∧
      Processed u m ((serveNext.run u)^[n] w) v f p x hn := by
  induction n with
  | zero =>
    refine ⟨by simp, start, fun l _ hl ↦ init.table l hl, fun i ↦ Fin.elim0 i, ?_⟩
    intro r
    have hr : r ∈ free (p.run x hn) := by
      rw [mem_free, mem_used]
      rintro ⟨i, _⟩
      exact Fin.elim0 i
    rw [ite_eq_left hr, pairing_zero]
    exact init.partners _ ((f r).isLt.trans_eq d.copies.symm)
  | succ n ih =>
    obtain ⟨y, z, rfl⟩ : ∃ y z, x = push y z := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    obtain ⟨safe, inv⟩ := ih z (Nat.le_of_succ_le hn) (Nat.le_of_succ_le len) (by
      intro r
      simpa [push, Fin.rev_succ] using requests r.succ) (by
      intro r
      rw [← p.past z y hn]
      simpa [Fin.tail, Fin.rev_succ] using answers r.succ)
    obtain ⟨ok, next⟩ := process_push h hb d y hn len inv
      (by simpa [push] using requests 0) (by simpa using answers 0)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, next⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact ok
    exact safe j lt

include d h hb in
/-- The complete transcript is now physical, still in odd cells. -/
theorem replay_spec (p : Rule X S) (x : Fin n → X) (hn : n ≤ Fintype.card S)
    (len : u.n = n) (requests : ∀ r, ∃ i, v i = x r ∧ u.request r.rev.val = (f i).val)
    (answers : ∀ r : Fin n, cell m (8+r.rev.val) = (f (p.run x hn r)).val) :
    replay.Safe u b m ∧ ∀ i : Fin n, cell (replay.run u m) (8+i.rev.val) =
      (f ((repair v f p).run x hn i)).val := by
  obtain ⟨safe, start, count, init⟩ := setup_spec h hb m
  obtain ⟨steps, inv⟩ := iterate_spec h hb d start init x hn len.ge requests answers
  have bound := len.symm.trans_le (h.rows.trans (d.copies.trans_le (copies_le d h.metric)))
  rw [replay, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run, count, len]
  exact ⟨⟨safe, by omega, bound, steps⟩, inv.past⟩

end OnlineMetricMatching.PathAllocation.ArrayFinalLabels
