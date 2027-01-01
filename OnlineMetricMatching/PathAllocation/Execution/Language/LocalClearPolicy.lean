module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalClear

/-!
# Returning answers with no residual real data

`Stmt.cleaned_plays` has the same logical premises as `Stmt.plays`. When the
sweep covers the address bound, `Stmt.cleaned_exec` also shows that every
final real cell is zero or retains its own initial value.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM RunningTime.Doubling

variable {k T n start d : ℕ} {s t : State} {c : Stmt} {b : ℕ → ℕ}

private theorem valid_get_le {a : Mem} {z : ℕ} {i : Addr} (h : i.Valid z a) :
    i.get a ≤ z := by
  cases i with
  | direct _ => exact h
  | indirect _ => exact h.2

/-- Neither logical bank can be written beyond the inclusive address bound.
Loop safety is needed only on the successive states of this execution. -/
theorem Stmt.Safe.above {u : Input} {a : Mem} {z i : ℕ}
    (hc : c.Safe u z a) (hi : z < i) :
    (c.run u a).nat i = a.nat i ∧ (c.run u a).real i = a.real i := by
  induction c generalizing a with
  | setN dst e =>
    rw [Safe] at hc
    exact ⟨Function.update_of_ne (valid_get_le hc.1 |>.trans_lt hi).ne' _ _, rfl⟩
  | setR dst e =>
    rw [Safe] at hc
    exact ⟨rfl, Function.update_of_ne (valid_get_le hc.1 |>.trans_lt hi).ne' _ _⟩
  | seq c d ih jh =>
    rw [Safe] at hc
    exact ⟨(jh hc.2).1.trans (ih hc.1).1, (jh hc.2).2.trans (ih hc.1).2⟩
  | branch g c d ih jh =>
    rw [Safe] at hc
    rw [run]
    split
    · exact ih (hc.2.1 ‹_›)
    · exact jh (hc.2.2 ‹_›)
  | loop j c ih =>
    rw [Safe] at hc
    rw [run]
    suffices ∀ m ≤ a.nat j, ((c.run u)^[m] a).nat i = a.nat i ∧
        ((c.run u)^[m] a).real i = a.real i from this _ le_rfl
    intro m hm
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m prev =>
      rw [Function.iterate_succ_apply']
      have h := ih (hc.2.2 m hm)
      have e := prev (by omega)
      exact ⟨h.1.trans e.1, h.2.trans e.2⟩

private theorem emit_iterations_real (p : Ports k T) (n : ℕ)
    (h : iterations (emitOne.run p) n s = some t) : t.real = s.real := by
  induction n generalizing s with
  | zero =>
    rw [iterations, Option.some.injEq] at h
    exact congrArg State.real h.symm
  | succ n ih =>
    rw [iterations] at h
    simp only [emitOne, Cmd.run, Op.apply, Option.bind_some] at h
    have he := ih h
    exact he

/-- Copy-out acts only on naturals, even without an input layout. -/
theorem emit_real {p : Ports k T} (h : (emit start).run p s = some t) :
    t.real = s.real := by
  rw [emit, Cmd.run, point, Cmd.run, run_literal, Option.bind_some, run_incBy,
    Option.bind_some, Cmd.run, Cmd.run, Op.apply, Option.bind_some, Cmd.run,
    Cmd.run, Op.apply, Option.bind_some, Cmd.run] at h
  have he := emit_iterations_real p _ h
  exact he

private theorem real_outside (hc : c.Safe (input s) (b k) (scratch s))
    (hr : Rep s (c.run (input s) (scratch s)) t)
    (i : ℕ) (h₁ : i ≠ 96) (h₂ : i ≠ 97)
    (hout : i < s.nat 31 ∨ s.nat 31 + b k < i) : t.real i = s.real i := by
  rcases hout with low | high
  · by_cases h : i = 1
    · subst i
      exact hr.oneR
    exact hr.lowR i ⟨h, by omega, low⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show s.nat 31 ≤ i by omega)
  exact (hr.real j).trans (hc.above (show b k < j by omega)).2

private theorem cleaned_spec (p : Ports k T) (hl : Layout s)
    (hs : s.nat 31 = slot k 29 40 96) (hk : s.nat 2 = k) (hn : s.nat 82 ≤ k)
    (hc : c.Safe (input s) (b k) (scratch s)) (start d : ℕ) :
    Exec p (c.cleaned start d) s (c.cleanedClock start d b k) (fun r ↦ PolicyFrame s r ∧
      (∀ j < s.nat 82, r.nat (s.nat 88 + j) =
        (c.run (input s) (scratch s)).nat (start + j)) ∧
      (b k < (k + 1)^d → ∀ i, r.real i = 0 ∨ r.real i = s.real i)) := by
  unfold Stmt.cleanedClock Stmt.policyClock Stmt.clock
  rw [← hs]
  have policy := Exec.seq (s := s.tick) (c.simulate p (Rep.initial hl).tick.tick hc)
    (fun t ht ↦ (emit_spec p ht hn start).frame (I := fun w ↦ ∃ v, w.real = v.real ∧
      Rep s (c.run (input s) (scratch s)) v) (fun _ h ↦ ⟨t, emit_real h, ht⟩))
  refine Exec.seq policy ?_
  rintro w ⟨⟨hw, ans⟩, t, eq, rep⟩
  have lo := hl.output.1
  have reg (i : ℕ) (hi : i = 2 ∨ i = 31) : w.nat i = s.nat i :=
    hw.nat i (by omega) (by omega) (by omega) (by omega) (by have := hl.large; omega)
  refine (clean_spec p d ((reg 2 (.inl rfl)).trans hk)).post ?_
  intro r hr
  refine ⟨⟨?_, ?_, hr.draws.trans hw.draws, hr.remaining.trans hw.remaining⟩, ?_, ?_⟩
  · intro i h l u z v
    exact (hr.nat i (by omega) (by omega)).trans (hw.nat i h l u z v)
  · intro i l u v
    rw [hr.real, reg 31 (.inr rfl), ite_eq_right (by omega)]
    exact hw.real i l u v
  · intro j hj
    exact (hr.nat _ (by omega) (by omega)).trans (ans j hj)
  intro bound i
  rw [hr.real, reg 31 (.inr rfl), eq]
  split
  · exact Or.inl rfl
  exact Or.inr (real_outside (b := b) (k := k) hc rep i (by omega) (by omega) (by omega))

/-- A sweep covering every valid logical address leaves only zeros and original
real values, without changing the component answers or the protected data. -/
theorem Stmt.cleaned_exec (p : Ports k T) (hl : Layout s)
    (hs : s.nat 31 = slot k 29 40 96) (hk : s.nat 2 = k) (hn : s.nat 82 ≤ k)
    (hc : c.Safe (input s) (b k) (scratch s)) (start d : ℕ) (hd : b k < (k + 1)^d) :
    Exec p (c.cleaned start d) s (c.cleanedClock start d b k) (fun r ↦ PolicyFrame s r ∧
      (∀ j < s.nat 82, r.nat (s.nat 88 + j) =
        (c.run (input s) (scratch s)).nat (start + j)) ∧
      ∀ i, r.real i = 0 ∨ r.real i = s.real i) :=
  (cleaned_spec p hl hs hk hn (b := b) hc start d).post fun _ h ↦ ⟨h.1, h.2.1, h.2.2 hd⟩

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)}

/-- Replay needs no lower bound on sweep depth. The natural answers have
already been copied and are disjoint from both temporary registers. -/
theorem Stmt.cleaned_plays (c : Stmt) (start d : ℕ) (b : ℕ → ℕ) {G : Tape T → Rule X S}
    (hk : Fintype.card S ≤ k)
    (correct : ∀ (ω : Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
      (u : Input), u.Describes v f k ω x → ∀ a : Mem,
      c.Safe u (b k) a ∧ ∀ r : Fin n, (c.run u a).nat (start + r.rev.val) =
        (f ((G ω).run x hn r)).val) :
    Plays v f k (c.cleaned start d) (c.cleanedClock start d b k) G := by
  intro p n x hn s h
  obtain ⟨safe, ans⟩ := correct p.tape x hn _ (describes h) (scratch s)
  have hlen : s.nat 82 ≤ k := h.rows.le.trans (hn.trans hk)
  refine (cleaned_spec p (layout h hn hk) h.scratch h.size hlen (b := b) safe start d).post ?_
  intro t ht
  exact ⟨ht.1, fun r ↦ (ht.2.1 r.rev.val (r.rev.isLt.trans_eq h.rows.symm)).trans (ans r)⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
