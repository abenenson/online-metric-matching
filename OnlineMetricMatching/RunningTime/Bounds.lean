module

public import OnlineMetricMatching.RunningTime.Guarantee

/-!
# Integer and clock bounds

A loop reads its bound once. That bound and every indirect address come from
the natural bank. No primitive can increase its maximum by more than one,
and none can reset the clock, rewind the tape or refill the request quota.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime

variable {k T : ℕ} {p : Ports k T} {s t u : State}

def State.Bounded (k : ℕ) (s : State) : Prop :=
  (∀ i, s.nat i ≤ k + s.ticks) ∧ s.draws ≤ s.ticks ∧ s.remaining ≤ k

/-- Composable invariant for the interpreter inside a single invocation. -/
structure Advances (k : ℕ) (s t : State) : Prop where
  time : s.ticks ≤ t.ticks
  fresh : s.draws ≤ t.draws
  quota : t.remaining ≤ s.remaining
  bounded : t.Bounded k

lemma Advances.trans (a : Advances k s t) (b : Advances k t u) : Advances k s u :=
  ⟨a.time.trans b.time, a.fresh.trans b.fresh, b.quota.trans a.quota, b.bounded⟩

lemma State.Bounded.tick (h : s.Bounded k) : Advances k s s.tick :=
  ⟨Nat.le_succ _, le_rfl, le_rfl,
    fun i ↦ (h.1 i).trans (Nat.le_succ _), h.2.1.trans (Nat.le_succ _), h.2.2⟩

private lemma write (h : s.Bounded k) (d a : ℕ) (ha : a ≤ k + s.ticks + 1) :
    Advances k s (s.tick.putN d a) := by
  refine ⟨Nat.le_succ _, le_rfl, le_rfl, ?_, h.2.1.trans (Nat.le_succ _), h.2.2⟩
  intro i
  by_cases he : i = d
  · simpa [State.putN, State.tick, he, Nat.add_assoc] using ha
  simpa [State.putN, State.tick, he] using (h.tick.bounded.1 i)

lemma Op.advances (o : Op) (hs : s.Bounded k) (h : o.apply p s.tick = some t) :
    Advances k s t := by
  cases o <;> simp only [Op.apply, Option.some.injEq] at h
  case request =>
    cases hq : p.current <;> simp [hq] at h
    obtain ⟨_, _, rfl⟩ := h
    have hd := Nat.sub_le s.remaining 1
    exact ⟨Nat.le_succ _, le_rfl, hd, hs.tick.bounded.1, hs.tick.bounded.2.1, hd.trans hs.2.2⟩
  case draw =>
    split at h <;> try contradiction
    cases h
    exact ⟨Nat.le_succ _, Nat.le_succ _, le_rfl, hs.tick.bounded.1,
      Nat.succ_le_succ hs.2.1, hs.2.2⟩
  all_goals
    repeat' first | split at h | contradiction
    cases h
    first
    | apply write hs
      first
      | exact Nat.zero_le _
      | exact Nat.succ_le_succ (hs.1 _)
      | exact (Nat.sub_le _ _).trans (hs.tick.bounded.1 _)
      | exact hs.tick.bounded.1 _
    | exact ⟨Nat.le_succ _, le_rfl, le_rfl, hs.tick.bounded⟩

private lemma loop_bounds {body : State → Option State}
    (hb : ∀ {s t}, s.Bounded k → body s = some t → Advances k s t)
    (n : ℕ) (hs : s.Bounded k) (h : iterations body n s = some t) : Advances k s t := by
  induction n generalizing s with
  | zero =>
    simp only [iterations, Option.some.injEq] at h
    exact h ▸ (show Advances k s s from ⟨le_rfl, le_rfl, le_rfl, hs⟩)
  | succ n ih =>
    rw [iterations, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, ht⟩ := h
    have a := hs.tick.trans (hb hs.tick.bounded hr)
    exact a.trans (ih a.bounded ht)

lemma Cmd.advances (c : Cmd) (hs : s.Bounded k) (h : c.run p s = some t) : Advances k s t := by
  induction c generalizing s t with
  | op o => exact o.advances hs h
  | seq a b ia ib =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, ht⟩ := h
    have h₁ := hs.tick.trans (ia hs.tick.bounded hr)
    exact h₁.trans (ib h₁.bounded ht)
  | branch test a b ia ib =>
    rw [run] at h
    split at h
    · exact hs.tick.trans (ia hs.tick.bounded h)
    · exact hs.tick.trans (ib hs.tick.bounded h)
  | loop i a ih =>
    exact hs.tick.trans (loop_bounds (body := a.run p) ih (s.nat i) hs.tick.bounded h)

variable {X : Type} [MetricSpace X] {v : Fin k → X} {ω : Tape T} {P : Program}

lemma initial_bounded (k : ℕ) : (initial k).Bounded k := by
  refine ⟨fun i ↦ ?_, Nat.zero_le _, Nat.zero_le _⟩
  by_cases h : i = 0 <;> simp [initial, h]

lemma Program.arrive_bounded {x : X} (hs : s.Bounded k) (h : P.arrive v ω x s = some t) :
    t.Bounded k := by
  simp only [arrive, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hi : State.Bounded k { s.tick with remaining := k } :=
    ⟨hs.tick.bounded.1, hs.tick.bounded.2.1, le_rfl⟩
  exact (P.respond.advances hi hr).bounded.tick.bounded

theorem Program.run_bounded {n : ℕ} {x : Fin n → X} {a : Fin n → ℕ}
    (h : P.run v ω x = some (t, a)) : t.Bounded k := by
  induction n generalizing t with
  | zero =>
    simp only [run, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨s, hs, rfl, _⟩ := h
    exact (P.setup.advances (initial_bounded k) hs).bounded
  | succ n ih =>
    simp only [run, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s, b⟩, hs, r, hr, rfl, _⟩ := h
    exact arrive_bounded (ih hs) hr

/-- In a certified run, every integer left in memory is polynomially bounded. -/
theorem Realizes.integer_bound {R : Rule X (Fin k)} (hr : Realizes P v ω R)
    {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
    ∃ s : State, P.run v ω x = some (s, fun i ↦ (R.run x h i).val) ∧
      (∀ i, s.nat i ≤ k + T) ∧ s.draws ≤ T := by
  obtain ⟨s, hs, ht⟩ := hr x h
  have hb := Program.run_bounded hs
  exact ⟨s, hs, fun i ↦ (hb.1 i).trans (Nat.add_le_add_left ht k), hb.2.1.trans ht⟩

/-- Even if one tried to choose different rules for the same instance and tape,
the driver determines every response on every feasible history. -/
theorem Realizes.unique {R Q : Rule X (Fin k)} (hr : Realizes P v ω R)
    (hq : Realizes P v ω Q) : R = Q := by
  have he : @R.run = @Q.run := by
    funext n x h i
    obtain ⟨_, ha, _⟩ := hr x h
    obtain ⟨_, hb, _⟩ := hq x h
    exact Fin.ext (congrFun (congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))) i)
  cases R
  cases Q
  congr 1

end OnlineMetricMatching.RunningTime
