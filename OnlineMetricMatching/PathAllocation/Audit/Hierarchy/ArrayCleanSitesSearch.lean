module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirstMinimum

/-!
# Clean first-success and minimum searches

`inner` transports an indexed certificate past a new binder without changing
its height polynomial. This lets `minimum` reuse a single score certificate
for both the candidate and its competitors.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {count fallback : Expr Γ ℕ}
  {test : Expr Γ.indexed ℕ} {score : Expr Γ.indexed ℝ}

/-- Advance the accumulator until the first success. -/
theorem sentinel (hc : Clean s count) (ht : Clean s test) :
    Clean s (ArrayFirst.sentinel count test) :=
  hc.foldN (lit 0) (ifLE (index ℕ) (acc ℕ)
    (ifLE ht.summand (lit 0) (index ℕ).succ (index ℕ)) (acc ℕ))

/-- Replace the end marker by a clean fallback. -/
theorem first (hc : Clean s count) (hf : Clean s fallback) (ht : Clean s test) :
    Clean s (ArrayFirst.first count fallback test) :=
  ifLE hc (hc.sentinel ht) hf (hc.sentinel ht)

/-- Scan for a failed test. -/
theorem all (hc : Clean s count) (ht : Clean s test) :
    Clean s (ArrayFirst.all count test) :=
  hc.indicator (hc.sentinel (ht.indicator (lit 0)))

/-- Drop the inserted index from both the witness and its machine state. -/
theorem inner {α : Type} [Bank α] [ValueHeight α] {e : Expr Γ.indexed α}
    (he : Clean s e) : Clean s (ArrayFirst.inner e) := by
  obtain ⟨y, eq, ⟨p, hp, tame⟩, recover⟩ := he.tame
  refine ⟨⟨ArrayFirst.inner y, fun loc t ↦ eq (loc.1.1, loc.2) t, ⟨p, hp, ?_⟩, ?_⟩,
    fun loc t ↦ he.direct (loc.1.1, loc.2) t⟩
  · intro L b u a v s loc t m hb le r ok room orig ctx src
    exact tame (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2)) hb le
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ ok room orig ctx src
  · intro u a v b loc t m r room safe
    exact recover (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2))
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ room safe

/-- Compare the candidate's score with a live competitor. -/
theorem compareLive (ht : Clean s test) (hs : Clean s score) :
    Clean s (ArrayFirst.compareLive test score) :=
  ifLE ht.inner (lit 0) (lit 1) (hs.outer.indicator hs.inner)

/-- Check liveness and all pairwise comparisons. -/
theorem isMinimum (hc : Clean s count) (ht : Clean s test) (hs : Clean s score) :
    Clean s (ArrayFirst.isMinimum count test score) :=
  ifLE ht (lit 0) (lit 0) (hc.outer.all (ht.compareLive hs))

/-- Scan for the first live minimizer, allowing an empty live set. -/
theorem minimum (hc : Clean s count) (ht : Clean s test) (hs : Clean s score) :
    Clean s (ArrayFirst.minimum count test score) :=
  hc.sentinel (hc.isMinimum ht hs)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
