module

public import OnlineMetricMatching.RunningTime.Commands.Execution

/-!
# The instruction clock is invisible to commands

Commands cannot read the clock. Inserting a dispatch tick before a
successful command therefore shifts the final clock by one and leaves
both banks, the draw cursor and the query quota unchanged.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

lemma op_tick (o : Op) (h : o.apply p s = some t) : o.apply p s.tick = some t.tick := by
  cases o <;> simp only [Op.apply,State.tick] at h ⊢
  case request =>
    cases e : p.current <;> simp only [e] at h ⊢
    · contradiction
    dsimp at h ⊢
    split at h
    · split at h
      · cases h
        simp_all [State.putR]
      · contradiction
    · contradiction
  all_goals
    repeat' first | split at h | contradiction
    cases h
    first | rfl | simp_all [State.putR]

lemma iterations_tick {f : State → Option State}
    (hf : ∀ {r u}, f r = some u → f r.tick = some u.tick) (n : ℕ)
    (h : iterations f n s = some t) : iterations f n s.tick = some t.tick := by
  induction n generalizing s with
  | zero => simpa [iterations] using congrArg State.tick (Option.some.inj h)
  | succ n ih =>
    rw [iterations] at h ⊢
    cases e : f s.tick with
    | none => simp [e] at h
    | some r =>
      rw [hf e,Option.bind_some]
      exact ih (by simpa [e] using h)

lemma run_tick {c : Cmd} (h : c.run p s = some t) : c.run p s.tick = some t.tick := by
  induction c generalizing s t with
  | op o => exact op_tick o h
  | seq a b ha hb =>
    rw [Cmd.run] at h ⊢
    cases e : a.run p s.tick with
    | none => simp [e] at h
    | some r =>
      rw [ha e,Option.bind_some]
      exact hb (by simpa [e] using h)
  | branch c a b ha hb =>
    have he : c.holds s.tick = c.holds s := by cases c <;> rfl
    rw [Cmd.run] at h ⊢
    rw [he]
    split at h <;> simp_all
  | loop reg body ih =>
    rw [Cmd.run] at h ⊢
    exact iterations_tick (fun h ↦ ih h) _ h

end OnlineMetricMatching.RunningTime.RAM
