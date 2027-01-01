module

public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayWatchCore

/-!
# Auditing bounded traversals

`constraints` isolates the checks along the executed path. Use `traverse_spec`
when the body may write chronological answers. For a service command,
`Spec.traverse` also carries the table permissions and protected prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Watch

open LocalArrays
open ArrayLayout (Effect)
open ArraySites (Reads)

variable {Q : ScalarChecks} {u : Input} {a : Mem} {b s i : ℕ}
  {count : Expr Scope.empty ℕ} {body : Stmt}

/-- No safety or index preservation is needed for this equivalence. The count
is read once from the initialized memory. Each body sees the state after the
preceding increments, even if it has since overwritten the count slot. -/
theorem constraints (basic : Basic Q) :
    (count.traverse s i body).checks Q u a ↔
      let z := ((count.code () s).run u a).putN (2*i) 0
      let c := Stmt.seq body (.setN (.direct (2*i)) (.succ (2*i)))
      (count.code () s).checks Q u a ∧
        ∀ j < z.nat (2*s), body.checks Q u ((c.run u)^[j] z) := by
  simp only [Expr.traverse, Stmt.checks, Stmt.run, Addr.get, N.eval,
    basic.nat, basic.loop, true_and, and_true]

/-- The body need only preserve the natural index and advance the invariant.
There is no restriction on the footprint of its other writes. -/
theorem traverse_spec (basic : Basic Q) (count : Expr Scope.empty ℕ)
    (checked : (count.code () s).checks Q u a)
    (hi : i < s) (ok : count.ok u a () s b) (len : count.eval u a () ≤ b)
    (room : 2*(s+count.extra) ≤ b) (I : ℕ → Mem → Prop)
    (init : ∀ m, Frame s (s+count.extra+1) a m → I 0 (m.putN (2*i) 0))
    (step : ∀ j < count.eval u a (), ∀ m, m.nat (2*i) = j → I j m →
      body.Safe u b m ∧ body.checks Q u m ∧ (body.run u m).nat (2*i) = j ∧
      I (j+1) ((body.run u m).putN (2*i) (j+1))) :
    (count.traverse s i body).Safe u b a ∧ (count.traverse s i body).checks Q u a ∧
      I (count.eval u a ()) ((count.traverse s i body).run u a) ∧
      ((count.traverse s i body).run u a).nat (2*i) = count.eval u a () := by
  obtain ⟨safe, post⟩ := count.traverse_spec (body := body) hi ok len room I init (by
    intro j hj m idx inv
    obtain ⟨h, _, rest⟩ := step j hj m idx inv
    exact ⟨h, rest⟩)
  refine ⟨safe, (constraints basic).mpr ⟨checked, ?_⟩, post⟩
  have h := count.run_spec ok room
  let w := (count.code () s).run u a
  let z := w.putN (2*i) 0
  let c := Stmt.seq body (.setN (.direct (2*i)) (.succ (2*i)))
  have size : z.nat (2*s) = count.eval u a () :=
    (Function.update_of_ne (show 2*s ≠ 2*i by omega) 0 w.nat).trans h.value
  have inv (j : ℕ) (hj : j ≤ count.eval u a ()) :
      ((c.run u)^[j] z).nat (2*i) = j ∧ I j ((c.run u)^[j] z) := by
    induction j with
    | zero => exact ⟨Function.update_self .., init w h.frame⟩
    | succ j ih =>
      obtain ⟨idx, prev⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨_, _, keep, next⟩ := step j hj _ idx prev
      rw [Function.iterate_succ_apply']
      unfold c
      rw [Stmt.run, Stmt.run, Addr.get, N.eval, keep]
      exact ⟨Function.update_self .., next⟩
  intro j hj
  have lt := Nat.lt_of_lt_of_eq hj size
  obtain ⟨idx, prev⟩ := inv j lt.le
  exact (step j lt _ idx prev).2.1

/-- The effect invariant of `ArrayLayout.Runs.traverse` with a fixed policy
on the count expression and each invocation of the body. -/
theorem Spec.traverse {c n : ℕ} {N R : Finset ℕ} (basic : Basic Q)
    (checked : (count.code () s).checks Q u a)
    (hc : c < s) (read : Reads u a () s b count n) (len : n ≤ b)
    (room : 2*(s+count.extra) ≤ b) (I : ℕ → Mem → Prop)
    (init : ∀ m, Frame s (s+count.extra+1) a m →
      Effect u.k c N R a (m.putN (2*c) 0) → I 0 (m.putN (2*c) 0))
    (step : ∀ j < n, ∀ m, m.nat (2*c) = j → I j m → Effect u.k c N R a m →
      Spec Q u b c N R m body ∧ (body.run u m).nat (2*c) = j ∧
      I (j+1) ((body.run u m).putN (2*c) (j+1))) :
    Spec Q u b c N R a (count.traverse s c body) ∧
      I n ((count.traverse s c body).run u a) ∧
      ((count.traverse s c body).run u a).nat (2*c) = n := by
  let J := fun j m ↦ I j m ∧ Effect u.k c N R a m
  obtain ⟨safe, audit, post, last⟩ := traverse_spec (body := body) basic count checked hc
    read.ok (read.eval.trans_le len) room J (by
      intro m f
      have e : Effect u.k c N R a (m.putN (2*c) 0) :=
        (Effect.of_frame f hc.le).trans (Effect.of_frame (Frame.putN m c 0) le_rfl)
      exact ⟨init m f e, e⟩) (by
      rintro j hj m idx ⟨inv, e⟩
      obtain ⟨run, keep, next⟩ := step j (hj.trans_eq read.eval) m idx inv e
      exact ⟨run.safe, run.checked, keep, next, (e.trans run.effect).trans
        (Effect.of_frame (Frame.putN _ c _) le_rfl)⟩)
  rw [read.eval] at post last
  exact ⟨⟨⟨safe, post.2⟩, audit⟩, post.1, last⟩

end OnlineMetricMatching.PathAllocation.Watch
