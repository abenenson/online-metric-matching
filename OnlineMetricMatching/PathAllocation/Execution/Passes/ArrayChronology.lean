module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayRowCycle

/-!
# Recording selected labels in chronological order

The pass runs one cycle for each input row. The cycle leaves its answer in
natural slot 2 and preserves the row counter in slot 0. The store copies
that answer to the natural bank at the current mark's logical address.
`traverse` tracks the entire prefix of answers alongside the cycle invariant.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayChronology

open LocalArrays
open ArrayLayout (passAddress passE passE_spec pass_address_le scalar_spec)
open LocalArrays.Expr (scalar)

/-- Write the selected label without changing the real mark at the same index. -/
def storeAnswer : Stmt := (scalar ℕ 2).store 4 (passE (scalar ℕ 0))

/-- Serve one row, then record the result before incrementing the counter. -/
def body (solve : Fin 2 → Stmt) (run : Fin 2) : Stmt :=
  .seq (ArrayRowCycle.cycle solve run) storeAnswer

/-- Start with fresh tables and traverse exactly the observed prefix. -/
def pass (solve : Fin 2 → Stmt) (run : Fin 2) : Stmt :=
  .seq ArrayRowCycle.init (Expr.n.traverse 4 0 (body solve run))

/-- The cycle budget already includes the pass table and the traversal scratch. -/
def budget (cost : ℕ → ℕ) : ℕ → ℕ := ArrayRowCycle.budget cost

theorem budget_poly {cost : ℕ → ℕ} (hc : RunningTime.RAM.Poly cost) :
    RunningTime.RAM.Poly (budget cost) :=
  ArrayRowCycle.budget_poly hc

variable {u : Input} {b n : ℕ} {a : Mem} {Q : ScalarChecks}

/-- The saved label is the only change outside the even scratch region. -/
theorem store_spec (hb : ArrayLayout.budget u.k ≤ b) {j w : ℕ} (hj : j < u.k)
    (idx : a.nat 0 = j) (val : a.nat 4 = w) :
    storeAnswer.Safe u b a ∧
    Frame 4 100 (a.putN (passAddress j) w) (storeAnswer.run u a) := by
  have small : 100 ≤ b := (Nat.le_add_left ..).trans hb
  have dst := passE_spec (Γ := Scope.empty) (v := ()) (a := a) (s := 4) hb
    (scalar_spec (i := 0) (by decide) idx) hj
  have src := scalar_spec (Γ := Scope.empty) (u := u) (b := b) (v := ()) (a := a)
    (s := 4) (i := 2) (by decide) val
  obtain ⟨safe, fr⟩ := (scalar ℕ 2).store_spec (passE (scalar ℕ 0)) src.ok dst.ok
    (by rw [dst.eval]; exact pass_address_le hb hj) (le_trans (by decide) small)
  rw [dst.eval, src.eval] at fr
  exact ⟨safe, fr.widen le_rfl (by decide)⟩

/-- A cycle can change its private tables and scratch space. The induction
records earlier labels separately so that the next cycle need only return
one label and preserve the pass table. -/
theorem traverse {start step : Stmt} {N R : Finset ℕ}
    (basic : Watch.Basic Q) (hb : ArrayLayout.budget u.k ≤ b)
    (hn : u.n = n) (hk : n ≤ u.k)
    (count : ∀ m, ((Expr.n (Γ := Scope.empty)).code () 4).checks Q u m)
    (store : ∀ m, storeAnswer.checks Q u m)
    (I : ℕ → Mem → Prop) (answer : Fin n → ℕ)
    (init : start.Safe u b a ∧ start.checks Q u a ∧ I 0 (start.run u a))
    (cycle : ∀ (i : Fin n) (m : Mem), m.nat 0 = i.val → I i.val m →
      Watch.Spec Q u b 1 N R m step ∧ I (i.val+1) (step.run u m) ∧
      (step.run u m).nat 4 = answer i)
    (frame : ∀ {i m z l t}, I i m → Frame l t m z → I i z)
    (save : ∀ {i m j}, I i m → j < u.k → ∀ w, I i (m.putN (passAddress j) w)) :
    let cmd := start.seq (Expr.n.traverse 4 0 (step.seq storeAnswer))
    cmd.Safe u b a ∧ cmd.checks Q u a ∧ I n (cmd.run u a) ∧
      ∀ i : Fin n, (cmd.run u a).nat (passAddress i.val) = answer i := by
  let J := fun j m ↦ I j m ∧ ∀ i : Fin n, i.val < j → m.nat (passAddress i.val) = answer i
  have small : 100 ≤ b := (Nat.le_add_left ..).trans hb
  have len := hn.trans_le ((ArrayLayout.vector_le hk).trans (ArrayLayout.W_le hb))
  obtain ⟨safe, checked, post, _⟩ := Watch.traverse_spec (body := step.seq storeAnswer)
    (i := 0) (s := 4) basic Expr.n (count (start.run u a)) (by decide) trivial len
    (le_trans (by decide) small) J (by
      intro m fr
      exact ⟨frame (frame init.2.2 fr) (Frame.putN m 0 0),
        fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩) (by
      rintro j hj m idx ⟨old, past⟩
      have lt : j < n := hj.trans_eq hn
      have bound := lt.trans_le hk
      obtain ⟨spec, next, val⟩ := cycle ⟨j, lt⟩ m idx old
      have time : (step.run u m).nat 0 = j := (spec.effect.namedN 0 (by decide)).trans idx
      obtain ⟨write, fr⟩ := store_spec hb bound time val
      rw [Stmt.Safe, Stmt.checks, Stmt.run]
      have inc := Frame.putN (storeAnswer.run u (step.run u m)) 0 (j+1)
      refine ⟨⟨spec.safe, write⟩, ⟨spec.checked, store _⟩, ?_,
        frame (frame (save next bound _) fr) inc, ?_⟩
      · have ne : 0 ≠ passAddress j := by unfold passAddress; omega
        exact (fr 0 (by intros; omega)).1.trans
          ((Function.update_of_ne ne (answer ⟨j, lt⟩) (step.run u m).nat).trans time)
      intro i hi
      have kept : _ = ((step.run u m).putN (passAddress j) (answer ⟨j, lt⟩)).nat
          (passAddress i.val) :=
        (inc.entry_eq ℕ (8+i.val)).trans (fr.entry_eq ℕ (8+i.val))
      refine kept.trans ?_
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | prev
      · have same : i = ⟨j, lt⟩ := Fin.ext eq
        subst i
        exact Function.update_self ..
      have ne : passAddress i.val ≠ passAddress j := by
        unfold passAddress ArrayLayout.passIndex
        omega
      exact (Function.update_of_ne ne (answer ⟨j, lt⟩) (step.run u m).nat).trans
        ((spec.effect.passN i.val (prev.trans bound)).trans (past i prev)))
  change J u.n _ at post
  rw [hn] at post
  dsimp only
  rw [Stmt.Safe, Stmt.checks, Stmt.run]
  exact ⟨⟨init.1, safe⟩, ⟨init.2.1, checked⟩, post.1, fun i ↦ post.2 i i.isLt⟩

end OnlineMetricMatching.PathAllocation.ArrayChronology
