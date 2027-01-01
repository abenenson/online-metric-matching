module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitCompiler
public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalClearPolicy

/-!
# Tracing a local call through output and cleanup

`Stmt.cleaned_trace` extends the checked compiler execution to the actual
return state. Both casts in the initializer read natural zero. The nested
sweep keeps real register 96 zero even if a store targets that register.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime BitTrace

variable {k T W d start : ℕ} {p : Ports k T} {s t : State}

private theorem put_zero (h : RealBound W s) (i : ℕ) {x : ℝ} (hz : x = 0) :
    RealBound W (s.putR i x) := by
  intro j
  by_cases hj : j = i
  · simpa [State.putR, hj, hz] using Fits.zero.mono (Nat.zero_le W)
  simpa [State.putR, hj] using h j

private theorem init_trace (h : RealBound W s) (run : cleanInit.run p s = some t) :
    Trace (Bounded W) p cleanInit s t ∧ t.real 96 = 0 := by
  simp only [cleanInit, Cmd.run, Op.apply, Option.bind_some, Option.some.injEq] at run
  subst t
  let a := s.tick.tick.putN 96 0
  let b := a.tick.tick.putR 96 (a.nat 96)
  let c := b.tick.tick.putR 97 (b.nat 96)
  let u := c.tick.tick.putN 96 (c.nat 2 + 1)
  have hb : RealBound W b :=
    put_zero (s := a.tick.tick) h 96 (by simp [a, State.putN])
  have hc : RealBound W c :=
    put_zero (s := b.tick.tick) hb 97 (by simp [b, a, State.putR, State.tick, State.putN])
  constructor
  · refine .seq (r := a) (.op rfl ⟨trivial, h, h⟩) ?_
    refine .seq (r := b) (.op rfl ⟨trivial, h, hb⟩) ?_
    refine .seq (r := c) (.op rfl ⟨trivial, hb, hc⟩) ?_
    exact .seq (r := u) (.op rfl ⟨trivial, hc, hc⟩) (.op rfl ⟨trivial, hc, hc⟩)
  simp [State.tick, State.putN, State.putR]

private theorem sweep_trace (h : RealBound W s) (hz : s.real 96 = 0)
    (run : (cleanLoop d).run p s = some t) : Trace (Bounded W) p (cleanLoop d) s t := by
  have ops : AllOps (fun o ↦ o = .storeR 97 96 ∨ o = .succ 97 97) (cleanLoop d) := by
    clear run
    induction d with
    | zero => exact ⟨.inl rfl, .inr rfl⟩
    | succ _ ih => exact ih
  let I := fun v : State ↦ RealBound W v ∧ v.real 96 = 0
  refine ((Trace.of_allOps run ops).transfer (I := I) (Q := Bounded W)
    ⟨h, hz⟩ (fun _ hv ↦ hv) ?_).1
  intro o u v he ho hu _
  rcases ho with rfl | rfl <;> cases Option.some.inj he
  · have hv := put_zero (s := u.tick) hu.1 (u.nat 97) hu.2
    refine ⟨⟨trivial, hu.1, hv⟩, hv, ?_⟩
    simp [State.putR, State.tick, Function.update_apply, hu.2]
  exact ⟨⟨trivial, hu.1, hu.1⟩, hu⟩

/-- Cleanup checks at the incoming height for any loop depth and pointer. -/
theorem clean_trace (h : RealBound W s) (run : (clean d).run p s = some t) :
    Trace (Bounded W) p (clean d) s t := by
  rw [clean, Cmd.run, Option.bind_eq_some_iff] at run
  obtain ⟨u, init, sweep⟩ := run
  obtain ⟨tr, hz⟩ := init_trace (show RealBound W s.tick from h) init
  exact .seq tr (sweep_trace (tr.real_bound h) hz sweep)

/-- One allowance covers the compiled body, output loop and scratch sweep.
The trace follows the two dispatches before the body starts. -/
theorem Stmt.cleaned_trace {c : Stmt} {b : ℕ} (hl : Layout s) (h : RealBound W s)
    (hc : c.Safe (input s) b (scratch s))
    (hw : c.checks (Heights.writes W) (input s) (scratch s))
    (run : (c.cleaned start d).run p s = some t) :
    Trace (Bounded W) p (c.cleaned start d) s t := by
  rw [cleaned, Cmd.run, Option.bind_eq_some_iff] at run
  obtain ⟨v, policyRun, sweep⟩ := run
  rw [policy, Cmd.run, Option.bind_eq_some_iff] at policyRun
  obtain ⟨u, body, output⟩ := policyRun
  have tr := c.trace_of_run (Rep.initial hl).tick.tick h hc hw body
  obtain ⟨out, hv⟩ := Trace.copyOnly output (emit_copyOnly start) (tr.real_bound h)
  exact .seq (.seq tr out) (clean_trace hv sweep)

end OnlineMetricMatching.PathAllocation.LocalArrays
