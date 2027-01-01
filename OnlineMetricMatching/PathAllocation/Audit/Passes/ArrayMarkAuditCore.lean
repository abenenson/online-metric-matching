module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgram
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCheckedFill

/-!
# Checking writes to the chronological score table

`Static` lists the scratch computations and natural commands checked independently
of the contents of the tables. `sweep_checks` uses the prefix of rows already
processed to check each real store, even when the initial scores are arbitrary.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkAudit

open LocalArrays ArrayMarkProgram
open ArraySites (Reads)
open Watch (Accepts Basic Tests)

/-- Fixed expression and command checks. None covers a score store. -/
structure Static (Q : ScalarChecks) (u : Input) : Prop where
  rows : Tests Q u Expr.n
  levels : Tests Q u ArrayMarkProgram.count
  address : Tests Q u (row time).address
  initial : Tests Q u (ArrayMarkProgram.cost time)
  raise : Tests Q u raiseScore
  finish : Tests Q u finishScore
  reset : ∀ m, ArrayMarkProgram.reset.checks Q u m
  save : ∀ m, ArrayMarkProgram.save.checks Q u m
  spend : ∀ m, ArrayMarkProgram.spend.checks Q u m

variable {Q : ScalarChecks} {u : Input} {a : Mem} {b i j : ℕ}

/-- Carry checks through a traversal with an invariant insensitive to scratch
and the counter. The step sees the actual index before the increment. -/
theorem traverse_checks {c : NatE} {body : Stmt} (basic : Basic Q) (tests : Tests Q u c)
    (hi : i < 4) (hc : Reads u a () 4 b c j) (len : j ≤ b) (space : 2*(4+c.extra) ≤ b)
    (I : ℕ → Mem → Prop) (stable : ∀ {r m z w}, I r m → Frame i w m z → I r z)
    (start : I 0 a)
    (step : ∀ r < j, ∀ m, m.nat (2*i) = r → I r m →
      body.Safe u b m ∧ body.checks Q u m ∧ Keep (i+1) m (body.run u m) ∧
      I (r+1) (body.run u m)) :
    (c.traverse 4 i body).checks Q u a ∧ I j ((c.traverse 4 i body).run u a) := by
  obtain ⟨_, audit, final, _⟩ := Watch.traverse_spec (body := body) basic c (tests a 4) hi
    hc.ok (hc.eval.trans_le len) space I (by
      intro m f
      exact stable (stable start (f.widen hi.le le_rfl)) (Frame.putN m i 0)) (by
      intro r hr m idx inv
      obtain ⟨safe, checked, keep, next⟩ := step r (hr.trans_eq hc.eval) m idx inv
      exact ⟨safe, checked, (keep i (Nat.lt_succ_self _)).trans idx,
        stable next (Frame.putN _ i _)⟩)
  rw [hc.eval] at final
  exact ⟨audit, final⟩

variable {X : Type} [MetricSpace X] {n : ℕ} (E : Env X n u b)
  {F : Fin n → ℕ} {Y : Fin n → ℝ}

include E in
/-- The accepted value is identified in the memory just before the store. -/
theorem score_checks (st : Static Q u) {t : Fin n} {e : RealE} {w : ℝ}
    (idx : a.nat 2 = t.val) (v : Reads u a () 4 b e w)
    (space : (row time).address.space e ≤ scratchSize) (tests : Tests Q u e)
    (accepted : Accepts Q w) : (scores e).checks Q u a := by
  have tm : Reads u a () 4 b time t.val := ⟨show 1 < 4 by decide, idx⟩
  obtain ⟨pos, hb⟩ := row_read E tm
  exact (Watch.store_spec e (row time) v.ok pos.ok (by rw [pos.eval]; exact hb)
    (scratch E space) st.address tests (by rw [v.eval]; exact accepted)).2.2

/-- The same rule applies to the first sweep and the final rescaling. Only
the new values need to be accepted, including when the old scores are unread. -/
theorem sweep_checks (basic : Basic Q) (st : Static Q u) (h : Tables E a F Y)
    (Z : Fin n → ℝ) (e : RealE) (space : (row time).address.space e ≤ scratchSize)
    (read : ∀ (t : Fin n) (m : Mem), m.nat 2 = t.val → Tables E m F (mix Y Z t.val) →
      Reads u m () 4 b e (Z t))
    (tests : Tests Q u e) (accepted : ∀ i, Accepts Q (Z i)) :
    (sweep e).checks Q u a ∧ Tables E ((sweep e).run u a) F Z := by
  obtain ⟨audit, tab⟩ := traverse_checks (body := scores e) basic st.rows
    (by decide : 1 < 4) (n_read E) (n_le E) (scratch E (by unfold scratchSize; omega))
    (fun j m ↦ Tables E m F (mix Y Z j)) (fun h f ↦ h.frame f)
    (by rw [mix_zero]; exact h) (by
      intro j hj m idx rep
      let t : Fin n := ⟨j, hj⟩
      have v := read t m idx rep
      obtain ⟨safe, keep, next⟩ := writeScore E rep (t := t) idx v space
      rw [mix_step Y Z t] at next
      exact ⟨safe, score_checks E st (t := t) idx v space tests (accepted t),
        keep.lower (by decide), next⟩)
  rw [mix_end] at tab
  exact ⟨audit, tab⟩

end OnlineMetricMatching.PathAllocation.ArrayMarkAudit
