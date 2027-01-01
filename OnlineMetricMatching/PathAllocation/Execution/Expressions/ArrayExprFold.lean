module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprOps

/-!
# Counted folds

`Expr.fold` evaluates the seed and count once. Its body sees the index and
the preceding accumulator. The invariant tracks the entire outer frame,
so a body can itself contain folds. `Expr.fold_eval` and `Expr.fold_ok`
allow proofs against a mathematical sequence of prefix values.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Expr

variable {Γ : Scope} {α : Type} [Bank α]

/-- Scalar recurrence in the original memory. -/
def scan (seed : Expr Γ α) (body : Expr (Γ.push α) α) (u : Input) (a : Mem)
    (v : Γ.Val) : ℕ → α
  | 0 => seed.eval u a v
  | j+1 => body.eval u a (v, j, scan seed body u a v j)

/-- Increment the index after copying the new accumulator into place. -/
def update (body : Expr (Γ.push α) α) (p : Γ.Loc) (t : ℕ) : Stmt :=
  .seq (body.code (p, t+2, t) (t+3))
    (.seq (Bank.copy α (.direct (2*t)) (.direct (2*(t+3))))
      (.setN (.direct (2*(t+2))) (.succ (2*(t+2)))))

/-- The two writes in an update preserve each other's data. -/
theorem finish {b t : ℕ} {u : Input} {w : Mem} {j : ℕ} {x : α}
    (room : 2*(t+3) ≤ b) (idx : slot ℕ w (t+2) = j) (val : slot α w (t+3) = x) :
    let c := Stmt.seq (Bank.copy α (.direct (2*t)) (.direct (2*(t+3))))
      (.setN (.direct (2*(t+2))) (.succ (2*(t+2))))
    c.Safe u b w ∧ Frame t (t+3) w (c.run u w) ∧
      slot ℕ (c.run u w) (t+2) = j+1 ∧ slot α (c.run u w) t = x := by
  dsimp only
  have ht : 2*t ≤ b := by omega
  have hi : 2*(t+2) ≤ b := by omega
  constructor
  · rw [Stmt.Safe, Stmt.Safe]
    exact ⟨Bank.safe ht room, hi, hi⟩
  rw [Stmt.run, Stmt.run, Bank.run, N.eval, Addr.get, Addr.get, Addr.get]
  let z := Bank.put w (2*t) (slot α w (t+3))
  have f : Frame t (t+1) w z := Bank.frame _ _ _
  have g := Frame.putN z (t+2) (z.nat (2*(t+2))+1)
  refine ⟨(f.widen le_rfl (by omega)).trans (g.widen (by omega) le_rfl), ?_, ?_⟩
  · have e := (f (2*(t+2)) (by intros; omega)).1
    exact (Function.update_self _ _ _).trans (congrArg Nat.succ (e.trans idx))
  exact (g.keep α (i := t) (by omega)).trans ((Bank.same _ _ _).trans val)

/-- Counted scan with a typed index and accumulator. Only actual prefix values
have to satisfy the body precondition. -/
def fold (count : Expr Γ ℕ) (seed : Expr Γ α) (body : Expr (Γ.push α) α) : Expr Γ α where
  eval u a v := seed.scan body u a v (count.eval u a v)
  ok u a v s b := seed.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
    ∀ j < count.eval u a v, body.ok u a (v, j, seed.scan body u a v j) s b
  extra := max (seed.space count) (3+body.extra)
  code p t := .seq (seed.pair count p t)
    (.seq (.setN (.direct (2*(t+2))) (.lit 0)) (.loop (2*(t+1)) (update body p t)))
  spec := by
    intro u a v s b p t z r ok room
    let d := max (seed.space count) (3+body.extra)
    obtain ⟨safe, f, init, len⟩ :=
      seed.pair_spec count r ok.1 ok.2.1 (le_max_left ..) room
    have ht : 2*(t+3) ≤ b := by omega
    let w := (seed.pair count p t).run u z
    let w₀ := w.putN (2*(t+2)) 0
    have g : Frame (t+2) (t+3) w w₀ := Frame.putN _ _ _
    have size : w₀.nat (2*(t+1)) = count.eval u a v :=
      (g.keep ℕ (i := t+1) (by omega)).trans len
    let I := fun (j : ℕ) (m : Mem) ↦ Frame t (t+d+1) z m ∧
      slot ℕ m (t+2) = j ∧ slot α m t = seed.scan body u a v j
    have start : I 0 w₀ :=
      ⟨f.trans (g.widen (by omega) (by omega)), Function.update_self ..,
        (g.keep α (i := t) (by omega)).trans init⟩
    have step : ∀ j < w₀.nat (2*(t+1)), ∀ m, I j m →
        (update body p t).Safe u b m ∧ I (j+1) ((update body p t).run u m) := by
      rintro j hj m ⟨fr, idx, val⟩
      have outer := r.next (t' := t+3) (by omega) fr
      have ready : Ready (Γ := Γ.push α) a (v, j, seed.scan body u a v j)
          s (p, t+2, t) (t+3) m :=
        ⟨outer.le, outer.base, outer.locals, by dsimp; omega, by dsimp; omega, idx, val⟩
      have step := body.spec ready (ok.2.2.2 j (hj.trans_eq size)) (by omega)
      obtain ⟨hs, hf, hn, ha⟩ := finish (u := u) ht
        ((step.frame.keep ℕ (i := t+2) (by omega)).trans idx) step.value
      rw [update, Stmt.Safe, Stmt.run]
      simp only [I, scan]
      exact ⟨⟨step.safe, hs⟩, (fr.trans
        (step.frame.widen (by omega) (by unfold d; omega))).trans
        (hf.widen le_rfl (by unfold d; omega)), hn, ha⟩
    obtain ⟨loopSafe, loopEnd⟩ :=
      loop_invariant I (by omega) (size.trans_le ok.2.2.1) start step
    rw [size] at loopEnd
    constructor
    · rw [Stmt.Safe, Stmt.Safe, Stmt.Safe]
      exact ⟨safe, ⟨(show 2*(t+2) ≤ b by omega), Nat.zero_le b⟩, loopSafe⟩
    · rw [Stmt.run, Stmt.run]
      exact loopEnd.2.2
    rw [Stmt.run, Stmt.run]
    exact loopEnd.1

/-- Identify every prefix from its initial value and recurrence. -/
theorem scan_eq {seed : Expr Γ α} {body : Expr (Γ.push α) α} {u a v}
    {f : ℕ → α} {n : ℕ} (init : seed.eval u a v = f 0)
    (step : ∀ j < n, body.eval u a (v, j, f j) = f (j+1)) :
    ∀ j ≤ n, seed.scan body u a v j = f j := by
  intro j hj
  induction j with
  | zero => exact init
  | succ j ih => rw [scan, ih (by omega), step j hj]

/-- Prefix induction rule for the output. -/
theorem fold_eval {count : Expr Γ ℕ} {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    {u a v} (f : ℕ → α) (init : seed.eval u a v = f 0)
    (step : ∀ j < count.eval u a v, body.eval u a (v, j, f j) = f (j+1)) :
    (count.fold seed body).eval u a v = f (count.eval u a v) :=
  scan_eq init step _ le_rfl

/-- Prefix induction rule for safety. -/
theorem fold_ok {count : Expr Γ ℕ} {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    {u a v s b} (f : ℕ → α) (init : seed.eval u a v = f 0)
    (step : ∀ j < count.eval u a v, body.eval u a (v, j, f j) = f (j+1))
    (hs : seed.ok u a v s b) (hc : count.ok u a v s b) (hb : count.eval u a v ≤ b)
    (ok : ∀ j < count.eval u a v, body.ok u a (v, j, f j) s b) :
    (count.fold seed body).ok u a v s b := by
  refine ⟨hs, hc, hb, fun j hj ↦ ?_⟩
  rw [scan_eq init step j hj.le]
  exact ok j hj

end Expr

end OnlineMetricMatching.PathAllocation.LocalArrays
