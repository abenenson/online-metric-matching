module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayHeightsCore
public import OnlineMetricMatching.PathAllocation.Audit.History.BitCompilerCopy

/-!
# Rational heights throughout compiled array programs

`Stmt.trace_of_run` follows the selected branch and the captured loop count.
`Stmt.simulate_checked` adds this trace to the compiler's execution guarantee
at the same clock bound. The source checks concern only executed real writes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM BitTrace

variable {k T L b : ℕ} {p : Ports k T} {s t r : State} {a : Mem}

/-- Recover a specification at the endpoint of the given execution. -/
private theorem post_of_run {c : Cmd} {B : ℕ} {Q : State → Prop}
    (spec : Exec p c t B Q) (run : c.run p t = some r) : Q r := by
  obtain ⟨u, hu, _, hq⟩ := spec
  exact Option.some.inj (hu.symm.trans run) ▸ hq

/-- A scalar computation may create a fresh real only in its final instruction.
Check that register against the actual output and inherit all other bounds. -/
private theorem finish {c : Cmd} {o : Op} (all : AllOps CopyOnly c)
    (field : BitTrace.Field o)
    (keep : ∀ u v : State, o.apply p u.tick = some v → ∀ i, i ≠ 96 → v.real i = u.real i)
    (ht : RealBound L t) (out : Fits L (r.real 96))
    (run : (Cmd.seq c (.op o)).run p t = some r) :
    Trace (Bounded L) p (.seq c (.op o)) t r := by
  rw [Cmd.run, Option.bind_eq_some_iff] at run
  obtain ⟨u, hu, last⟩ := run
  obtain ⟨tr, bound⟩ := Trace.copyOnly hu all (show RealBound L t.tick from ht)
  refine .seq tr (.op last ⟨field, bound, ?_⟩)
  intro i
  by_cases e : i = 96
  · exact e.symm ▸ out
  rw [keep u r last i e]
  exact bound i

/-- In particular both operand fetches of a binary operation are checked.
Only the last instruction needs the height of the source result. -/
theorem R.trace_of_run {e : R} (h : Rep s a t) (ht : RealBound L t)
    (he : e.Valid (input s) b a) (fit : Fits L (e.eval (input s) a))
    (run : e.code.run p t = some r) : Trace (Bounded L) p e.code t r := by
  have out : Fits L (r.real 96) := by
    rw [(post_of_run (R.spec p h he) run).2]
    exact fit
  cases e with
  | read src => exact (Trace.copyOnly run (fetchR_copyOnly 96 31 src) ht).1
  | metric i => exact (Trace.copyOnly run (fetchR_copyOnly 96 87 (.indirect i)) ht).1
  | cache i => exact (Trace.copyOnly run (fetchR_copyOnly 96 5 (.indirect i)) ht).1
  | cast i =>
    refine finish (o := .cast 96 96) (fetchN_copyOnly 96 31 (.direct i)) True.intro ?_ ht out run
    intro u v hv j hj
    cases Option.some.inj hv
    exact Function.update_of_ne hj _ _
  | bin op i j =>
    refine finish (o := op.code) (pairR_copyOnly i j) ?_ ?_ ht out run
    · cases op <;> exact True.intro
    intro u v hv m hm
    cases op <;> simp only [FieldOp.code, Op.apply] at hv
    all_goals
      try split at hv <;> try contradiction
      cases Option.some.inj hv
      exact Function.update_of_ne hm _ _

namespace Stmt

variable {c : Stmt}

/-- A bounded trace of the very run supplied by the caller, with no restriction
on the number of sites or the values of natural registers. -/
theorem trace_of_run (h : Rep s a t) (ht : RealBound L t) (hc : c.Safe (input s) b a)
    (hw : c.checks (Heights.writes L) (input s) a) (run : c.compile.run p t = some r) :
    Trace (Bounded L) p c.compile t r := by
  induction c generalizing t r a with
  | setN d e =>
    rw [compile] at run ⊢
    exact (Trace.copyOnly run ⟨e.copyOnly, point_copyOnly 31 d, True.intro⟩ ht).1
  | setR d e =>
    rw [Safe] at hc
    rw [checks] at hw
    rw [compile] at run ⊢
    rw [Cmd.run, Option.bind_eq_some_iff] at run
    obtain ⟨u, hu, hr⟩ := run
    have tr := R.trace_of_run h.tick ht hc.2 hw hu
    exact .seq tr (Trace.copyOnly hr ⟨point_copyOnly 31 d, True.intro⟩ (tr.real_bound ht)).1
  | seq c d ih jh =>
    rw [Safe] at hc
    rw [checks] at hw
    rw [compile] at run ⊢
    rw [Cmd.run, Option.bind_eq_some_iff] at run
    obtain ⟨u, hu, hr⟩ := run
    have tr := ih h.tick ht hc.1 hw.1 hu
    have rep := post_of_run (simulate p h.tick hc.1) hu
    exact .seq tr (jh rep (tr.real_bound ht) hc.2 hw.2 hr)
  | branch g c d ih jh =>
    rw [Safe] at hc
    rw [checks] at hw
    rw [compile] at run ⊢
    rw [Cmd.run, Option.bind_eq_some_iff] at run
    obtain ⟨u, hu, hr⟩ := run
    obtain ⟨rep, test⟩ := post_of_run (g.spec p h.tick hc.1) hu
    obtain ⟨tr, bound⟩ := Trace.copyOnly hu g.copyOnly (show RealBound L t.tick from ht)
    refine .seq tr ?_
    rw [Cmd.run] at hr
    split at hr
    · rename_i yes
      have ok := test.mp yes
      exact .yes yes (ih rep.tick bound (hc.2.1 ok) (hw.2.1 ok) hr)
    · rename_i no
      have ok := mt test.mpr no
      exact .no no (jh rep.tick bound (hc.2.2 ok) (hw.2.2 ok) hr)
  | loop i c ih =>
    rw [Safe] at hc
    rw [checks] at hw
    rw [compile] at run ⊢
    rw [Cmd.run, Option.bind_eq_some_iff] at run
    obtain ⟨u, hu, hr⟩ := run
    obtain ⟨rep, count, _⟩ := post_of_run (fetchN_spec p h.tick (d := 96) (base := 31)
      (i := .direct i) (b := b) (by decide) (by decide) le_rfl hc.1 (fun _ f ↦ f.nat i)) hu
    obtain ⟨tr, bound⟩ := Trace.copyOnly hu (fetchN_copyOnly 96 31 (.direct i))
      (show RealBound L t.tick from ht)
    let I := fun j v ↦ Rep s ((c.run (input s))^[j] a) v ∧ RealBound L v
    refine .seq tr (Trace.loop_of_run hr I ⟨rep.tick, bound⟩ ?_).1
    intro j hj v w _ hv step _
    rw [count] at hj
    have safe := hc.2.2 j hj
    have body := ih hv.1.tick hv.2 safe (hw.2 j hj) step
    refine ⟨body, ?_, body.real_bound hv.2⟩
    rw [Function.iterate_succ_apply']
    exact post_of_run (simulate p hv.1.tick safe) step

/-- The original clock and final representation, together with checks on every
executed primitive of the compiled program. -/
theorem simulate_checked (p : Ports k T) (h : Rep s a t) (ht : RealBound L t)
    (hc : c.Safe (input s) b a) (hw : c.checks (Heights.writes L) (input s) a) :
    Exec p c.compile t (c.time (s.nat 31) b) (fun r ↦
      Rep s (c.run (input s) a) r ∧ Trace (Bounded L) p c.compile t r) :=
  (simulate p h hc).frame fun _ run ↦ trace_of_run h ht hc hw run

end Stmt
end OnlineMetricMatching.PathAllocation.LocalArrays
