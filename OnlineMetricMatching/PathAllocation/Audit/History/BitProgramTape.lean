module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace
public import OnlineMetricMatching.RunningTime.Commands.Driver

/-!
# Replay on a longer tape

`Trace.extend` preserves the exact states on a tape with the same prefix.
The final draw count still fits the original tape. This lets the setup
specification on a long tape certify a necessary budget on a shorter one.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

variable {k T U : ℕ} {p : Ports k T} {s t : State} {η : Tape U}

private theorem extend_op {o : Op} (h : o.apply p s.tick = some t)
    (hle : T ≤ U) (he : ∀ i, p.tape i = η (Fin.castLE hle i)) (hs : s.draws ≤ T) :
    o.apply (⟨p.sites, p.current, η⟩ : Ports k U) s.tick = some t ∧ t.draws ≤ T := by
  cases o
  case draw =>
    rw [Op.apply] at h ⊢
    split at h
    · rename_i hi
      rw [dite_eq_left (hi.trans_le hle)]
      rw [he] at h
      cases h
      exact ⟨rfl, hi⟩
    contradiction
  all_goals
    refine ⟨h, ?_⟩
    simp only [Op.apply, Option.some.injEq] at h
  case request =>
    cases hq : p.current <;> simp [hq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact hs
  all_goals
    repeat' first | split at h | contradiction
    cases h
    exact hs

/-- The same checked path runs on any extension. In particular the number of
draws on that path cannot exceed the length of the original tape. -/
theorem Trace.extend {P : Check} {c : Cmd} (h : Trace P p c s t)
    (hle : T ≤ U) (he : ∀ i, p.tape i = η (Fin.castLE hle i)) (hs : s.draws ≤ T) :
    Trace P (⟨p.sites, p.current, η⟩ : Ports k U) c s t ∧ t.draws ≤ T := by
  revert hs
  induction h using Trace.rec (motive_2 := fun a n u v _ ↦ u.draws ≤ T →
      Iter P (⟨p.sites, p.current, η⟩ : Ports k U) a n u v ∧ v.draws ≤ T) with
  | op h hp =>
    intro hs
    obtain ⟨ha, ht⟩ := extend_op h hle he hs
    exact ⟨.op ha hp, ht⟩
  | seq _ _ ia ib =>
    intro hs
    obtain ⟨ha, hr⟩ := ia hs
    obtain ⟨hb, ht⟩ := ib hr
    exact ⟨.seq ha hb, ht⟩
  | yes h _ ih => exact fun hs ↦ ⟨.yes h (ih hs).1, (ih hs).2⟩
  | no h _ ih => exact fun hs ↦ ⟨.no h (ih hs).1, (ih hs).2⟩
  | loop _ ih => exact fun hs ↦ ⟨.loop (ih hs).1, (ih hs).2⟩
  | zero hs => exact ⟨.zero, hs⟩
  | succ _ _ ia ib hs =>
    obtain ⟨ha, hr⟩ := ia hs
    obtain ⟨hb, ht⟩ := ib hr
    exact ⟨.succ ha hb, ht⟩

open RAM

/-- Even the empty request list forces the driver to read its entire random block.
Replay the successful zero tape on a sufficiently long zero tape, where the setup
postcondition identifies the draw count. -/
theorem driver_tape_le {X : Type} [MetricSpace X] {v : Fin k → X}
    {d a : ℕ} {response : Cmd} {ratio : ℝ}
    (h : Solves (driver d a response) v T ratio) : (k + 1)^d ≤ T := by
  obtain ⟨R, hr, _⟩ := h
  obtain ⟨u, hu, _⟩ := hr (fun _ ↦ 0) (Fin.elim0 : Fin 0 → X) (Nat.zero_le _)
  simp only [Program.run, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at hu
  obtain ⟨s, hs, _⟩ := hu
  let U := max T ((k + 1)^d)
  let q := source v (fun _ : Fin U ↦ 0)
  obtain ⟨he, hd⟩ := (Trace.trivial hs).extend (η := q.tape) (le_max_left _ _)
    (fun _ ↦ rfl) (Nat.zero_le _)
  obtain ⟨t, ht, _, hi⟩ := setup_spec q d a (le_max_right _ _)
  have eq : s = t := Option.some.inj (he.run.symm.trans ht)
  exact hi.draws.ge.trans (eq ▸ hd)

end OnlineMetricMatching.PathAllocation.BitTrace
