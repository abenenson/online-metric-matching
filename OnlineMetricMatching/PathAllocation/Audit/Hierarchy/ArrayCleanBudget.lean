module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudget
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayNames

/-!
# Height and direct writes for offer budgets and ball counts

`budget_nearBudget` and `budget_farBudget` accept counts from any clean expression.
`names_uniform` uses the same distance expression at two loop depths. The key step
`names_second` transports its height witness past the intervening index.
All certificates concern code alone. Evaluation bounds and nonzero denominators
belong to the separate safety proofs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}

/-! ## Scales and parameters -/

/-- Integer size parameter computed from the input size. -/
theorem budget_sizeK : Clean s (Expr.sizeK (Γ := Γ)) :=
  (lit 10).add (ceilLog 2 k)

/-- Real size parameter. -/
theorem budget_sampleK : Clean s (Expr.sampleK (Γ := Γ)) :=
  budget_sizeK.cast

/-- Logarithmic sample parameter. -/
theorem budget_sampleL : Clean s (Expr.sampleL (Γ := Γ)) :=
  (ceilLog 2 budget_sizeK).succ

/-- Depth of the refinement. -/
theorem budget_depth : Clean s (Expr.depth (Γ := Γ)) :=
  ceilLog 4 (budget_sizeK.pow 3)

/-- Number of distance bins. -/
theorem budget_binCount : Clean s (Expr.binCount (Γ := Γ)) :=
  (ceilLog 2 ((lit 16).mul (k.pow 12))).succ

/-- Last doubling index. -/
theorem budget_last : Clean s (Expr.last (Γ := Γ)) :=
  ceilLog 2 (k.pow 3)

/-- Level scale at a computed index. -/
theorem budget_level {i : Expr Γ ℕ} (hi : Clean s i) : Clean s (Expr.level i) :=
  (lit 4).cast.powR hi

/-- Dyadic bin endpoint at a computed index. -/
theorem budget_lo {j : Expr Γ ℕ} (hj : Clean s j) : Clean s (Expr.lo j) :=
  (lit 2).cast.powR hj

/-- Sample coefficient β. -/
theorem budget_beta : Clean s (Expr.beta (Γ := Γ)) :=
  (lit 1).cast.div (budget_sampleL.cast.powLitR 5)

/-- Depth coefficient δ. -/
theorem budget_delta : Clean s (Expr.delta (Γ := Γ)) :=
  (lit 1).cast.div ((lit 4).cast.mulR (budget_depth.cast.addR (lit 2).cast))

/-- Decay coefficient ρ. -/
theorem budget_rho : Clean s (Expr.rho (Γ := Γ)) :=
  (lit 1).cast.subR ((lit 1).cast.div ((lit 100).cast.mulR budget_sampleL.cast))

/-! ## Offers and charges -/

variable {x y c : Expr Γ ℕ} {q a H R : Expr Γ ℝ}

/-- Rounded binary logarithm of a population ratio. -/
theorem budget_bitsRatio (hx : Clean s x) (hy : Clean s y) :
    Clean s (Expr.bitsRatio x y) :=
  (ceilLog 2 ((hx.cast.div hy.cast).ceilUpTo k)).cast

/-- Both branches of the near offer, including the population ratio. -/
theorem budget_nearBudget (hq : Clean s q) (ha : Clean s a) (hx : Clean s x)
    (hy : Clean s y) (hc : Clean s c) : Clean s (Expr.nearBudget q a x y c) :=
  ifLE (hq.div (lit 256).cast) ha (((lit 4).cast.mulR budget_sampleK).mulR hq)
    (hq.mulR (((lit 1).cast.addR (budget_bitsRatio hx hy)).addR (ceilLog 2 hc).cast))

/-- Far offer from the raw name count. -/
theorem budget_farBudget (hq : Clean s q) (hc : Clean s c) :
    Clean s (Expr.farBudget q c) :=
  hq.mulR (ceilLog 2 hc).cast

/-- Capped near weight. -/
theorem budget_nearWeight (ha : Clean s a) (hq : Clean s q) :
    Clean s (Expr.nearWeight a q) :=
  (lit 1).cast.smaller (((lit 512).cast.mulR ha).div hq)

/-- Capped far weight. -/
theorem budget_farWeight (ha : Clean s a) (hH : Clean s H) :
    Clean s (Expr.farWeight a H) :=
  (lit 1).cast.smaller (((lit 4).cast.mulR ha).div hH)

/-- Charge coefficient at the given mark. -/
theorem budget_xi (ha : Clean s a) (hR : Clean s R) : Clean s (Expr.xi a R) :=
  ((lit 1).cast.div (lit 64).cast).mulR ((ha.div hR).smaller ((hR.div ha).powLitR 2))

/-! ## Site and name scans -/

variable {count : Expr Γ ℕ} {distance : Expr Γ.indexed ℝ} {radius : Expr Γ ℝ}
  {same : Expr Γ.indexed.indexed ℕ} {hit : Expr Γ.indexed ℕ}

/-- Skip the outer loop index in both the code and its recoverable witness.
The inner index remains available and the same polynomial works. -/
theorem names_second (hd : Clean s distance) : Clean s (ArrayNames.second distance) := by
  obtain ⟨y, eq, ⟨p, hp, tame⟩, recover⟩ := hd.tame
  refine ⟨⟨ArrayNames.second y, fun loc t ↦ eq (loc.1.1, loc.2) t, ⟨p, hp, ?_⟩, ?_⟩,
    fun loc t ↦ hd.direct (loc.1.1, loc.2) t⟩
  · intro L b u m v s loc t z hb le r ok room orig ctx src
    exact tame (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2)) hb le
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ ok room orig ctx src
  · intro u m v b loc t z r room safe
    exact recover (v := (v.1.1, v.2)) (loc := (loc.1.1, loc.2))
      ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩ room safe

/-- Joint radius and selection test. -/
theorem names_selected {test : Expr Γ ℕ} (ha : Clean s a) (hr : Clean s radius)
    (ht : Clean s test) : Clean s (ArrayNames.selected a radius test) :=
  ifLE ha hr (ifLE ht (lit 1) ((lit 1).indicator ht) (lit 0)) (lit 0)

/-- Count sites passing any clean indexed test inside the ball. -/
theorem names_tally (hc : Clean s count) (hd : Clean s distance) (hr : Clean s radius)
    (ht : Clean s hit) : Clean s (ArrayNames.tally count distance radius hit) :=
  hc.sumN (names_selected hd hr.outer ht)

/-- Site count without filtering by name. -/
theorem names_sites (hc : Clean s count) (hd : Clean s distance) (hr : Clean s radius) :
    Clean s (ArrayNames.sites count distance radius) :=
  names_tally hc hd hr (lit 1)

/-- Scan for occurrences before the current index. -/
theorem names_earlier (hd : Clean s distance) (hr : Clean s radius) (hs : Clean s same) :
    Clean s (ArrayNames.earlier distance radius same) :=
  names_tally idx (names_second hd) hr.outer hs

/-- Count first occurrences inside the ball. -/
theorem names_distinct (hc : Clean s count) (hd : Clean s distance) (hr : Clean s radius)
    (hs : Clean s same) : Clean s (ArrayNames.distinct count distance radius same) :=
  names_tally hc hd hr ((names_earlier hd hr hs).indicator (lit 0))

/-- Test for a target in the ball. -/
theorem names_member (hc : Clean s count) (hd : Clean s distance) (hr : Clean s radius)
    (ht : Clean s hit) : Clean s (ArrayNames.member count distance radius hit) :=
  (lit 1).indicator (names_tally hc hd hr ht)

/-- Uniform weight computed with arbitrary clean comparison and membership tests. -/
theorem names_uniform (hc : Clean s count) (hd : Clean s distance) (hr : Clean s radius)
    (hs : Clean s same) (ht : Clean s hit) :
    Clean s (ArrayNames.uniform count distance radius same hit) :=
  ifLE (lit 1) (names_member hc hd hr ht)
    ((lit 1).cast.div (names_distinct hc hd hr hs).cast) (lit 0).cast

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
