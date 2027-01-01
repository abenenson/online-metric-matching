module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkTrial

/-!
# Clean expressions for the marker's spending trial

`markInCut` keeps the polynomial of a row expression when the enclosing scan
adds a cut and its accumulator. Thus `markChosen` can use the natural fold
rule even though each step computes a real sum.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayMarkTrial

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {e : Operands Γ}

/-- Test both endpoints of the open cost interval. -/
theorem markSmall {c d : Expr Γ ℝ} (hc : Clean s c) (hd : Clean s d) :
    Clean s (small c d) :=
  ifLE hc (lit 0).cast (lit 0) (ifLE hd hc (lit 0) (lit 1))

/-- The radius comparison is already part of the near flag. -/
theorem markAvailable (hs : Clean s e.spent) (hn : Clean s e.near)
    (hc : Clean s e.cost) (hd : Clean s e.d) : Clean s (available e) :=
  ifLE (lit 1) hs (lit 0) (ifLE (lit 1) hn (markSmall hc hd.outer) (lit 0))

/-- Project away the cut's two slots, retaining the row index. -/
theorem markInCut {x : Expr Γ.indexed ℝ} (hx : Clean s x) : Clean s (inCut x) := by
  obtain ⟨y, eq, ⟨p, hp, tame⟩, recover⟩ := hx.tame
  refine ⟨⟨inCut y, fun loc t ↦ eq (loc.1.1, loc.2) t, ⟨p, hp, ?_⟩, ?_⟩,
    fun loc t ↦ hx.direct (loc.1.1, loc.2) t⟩
  · intro L b u a v s loc t m hb le r ok room orig ctx src
    exact tame (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2)) hb le
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ ok room orig ctx.1 src
  · intro u a v b loc t m r room safe
    exact recover (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2))
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ room safe

/-- Only available rows contribute to the prefix sum. -/
theorem markTrialMass (ha : Clean s (available e)) (hc : Clean s e.cost)
    (hx : Clean s e.current) : Clean s (trialMass e) :=
  (hx.lift ℕ).addR ((index ℕ).sum (markInCut (ifLE (lit 1) ha hc (lit 0).cast)))

/-- The cut scan carries a natural answer across steps. -/
theorem markStep (hd : Clean s e.d) (hm : Clean s (trialMass e)) : Clean s (step e) :=
  ifLE (index ℕ) (acc ℕ)
    (ifLE (hd.lift ℕ) hm (index ℕ) (index ℕ).succ) (acc ℕ)

/-- The same successor supplies the scan length and the failure sentinel. -/
theorem markChosen (ht : Clean s e.t) (hx : Clean s e.current) (hd : Clean s e.d)
    (hs : Clean s (step e)) : Clean s (chosen e) :=
  ifLE (lit 1) (markSmall hx hd) (ht.succ.foldN (lit 0) hs) ht.succ

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
