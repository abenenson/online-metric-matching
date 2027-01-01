module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanIndex
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanMenu
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSitesSearch
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupport
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayRouteSteps
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayWitness

/-!
# Clean support, route steps and eligibility tests

`support_allowed` and `support_factor` use the live-site scan. The two kinds of
route step share `routeSteps_decode` for both lengths and incidence. In
`witness_eligible` the site, bin and level scans each introduce one index.
All three families preserve the caller's scratch frontier.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {run v w t d i j x y : Expr Γ ℕ}

/-! ## Support and discount -/

theorem support_both (hi : Clean s i) (hj : Clean s j) : Clean s (ArraySupport.both i j) :=
  ifLE hi (lit 0) (lit 0) hj

theorem support_either (hi : Clean s i) (hj : Clean s j) : Clean s (ArraySupport.either i j) :=
  ifLE hi (lit 0) hj (lit 1)

theorem support_invert (hi : Clean s i) : Clean s (ArraySupport.invert i) :=
  hi.indicator (lit 0)

theorem support_same (hi : Clean s i) (hj : Clean s j) : Clean s (ArraySupport.same i j) :=
  ifLE hi hj (hj.indicator hi) (lit 0)

theorem support_strict (hi : Clean s i) (hj : Clean s j) : Clean s (ArraySupport.strict i j) :=
  ifLE hj hi (lit 0) (lit 1)

/-- Test both ancestry and the terminal height. -/
theorem support_terminal (hr : Clean s run) (hv : Clean s v) (ht : Clean s t) :
    Clean s (ArraySupport.terminal run v t) :=
  support_both (hr.cells_above hv ht)
    (support_same ht.cells_height (hv.cells_height.sub budget_depth))

/-- Count live sites in the cell with both keys lifted past the site index. -/
theorem support_belowLive (hr : Clean s run) (ht : Clean s t) :
    Clean s (ArraySupport.belowLive run t) :=
  support_strict (lit 0) (siteCount.sumNSlots (lit 1)
    (support_both idx.gameInput_live (hr.outer.cells_cell ht.outer idx)))

theorem support_supported (hr : Clean s run) (hd : Clean s d) :
    Clean s (ArraySupport.supported run d) :=
  support_both (support_same hd.cells_height (lit 0)) (hr.support_belowLive hd)

/-- A route can extend to a supported leaf or stop at a dead terminal. -/
theorem support_allowed (hr : Clean s run) (hv : Clean s v) (ht : Clean s t) (hd : Clean s d) :
    Clean s (ArraySupport.allowed run v t d) :=
  support_both (hr.support_terminal hv ht) (support_either
    (support_both (hr.support_supported hd) (hr.cells_above ht hd))
    (support_both (support_same hd ht) (hr.support_belowLive ht).support_invert))

theorem support_lostAt (hr : Clean s run) (hv : Clean s v) (hw : Clean s w) :
    Clean s (ArraySupport.lostAt run v w) :=
  support_both
    (support_both (support_strict hw.cells_height raw_levels)
      (hr.support_belowLive hw).support_invert)
    (support_both (hr.cells_above hw hv) (support_strict hv.cells_height hw.cells_height))

/-- Count the losses only at occupied vertex addresses. -/
theorem support_lost (hr : Clean s run) (hv : Clean s v) :
    Clean s (ArraySupport.lost run v) :=
  hr.support_verts.size.sumNSlots (hr.outer.support_verts.active idx)
    (hr.outer.support_lostAt hv.outer idx)

theorem support_discount (hr : Clean s run) (hv : Clean s v) :
    Clean s (ArraySupport.discount run v) :=
  budget_rho.powR (hr.support_lost hv)

/-- The discount exponent comes from the occupied-vertex scan. -/
theorem support_factor (hr : Clean s run) (hv : Clean s v) :
    Clean s (ArraySupport.factor run v) :=
  ((lit 8).cast.mulR budget_beta).mulR (hr.support_discount hv)

/-! ## Tree edges and jumps -/

/-- The jump branch receives the offset in the site part of the step array. -/
theorem routeSteps_decode {α : Type} [Bank α] [ValueHeight α] {base : Expr Γ α}
    {jump : Expr Γ ℕ → Expr Γ α} (hi : Clean s i) (hb : Clean s base)
    (hj : ∀ {a}, Clean s a → Clean s (jump a)) :
    Clean s (ArrayRouteSteps.decode i base jump) :=
  ifLE cells_size hi (hj (hi.sub cells_size)) hb

theorem routeSteps_terminal (hr : Clean s run) (hv : Clean s v) (hx : Clean s x) :
    Clean s (ArrayRouteSteps.terminal run v x) :=
  hr.cells_node (hv.cells_height.sub budget_depth) hx

theorem routeSteps_src (hr : Clean s run) (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayRouteSteps.src run v i) :=
  routeSteps_decode hi (hr.cells_parent hi) fun hx ↦ hr.routeSteps_terminal hv hx

theorem routeSteps_dst (hr : Clean s run) (_hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayRouteSteps.dst run v i) :=
  routeSteps_decode hi hi fun hx ↦ hr.cells_node (lit 0) hx

/-- The terminal determines the length of a jump. -/
theorem routeSteps_len (hr : Clean s run) (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayRouteSteps.len run v i) :=
  routeSteps_decode hi hi.cells_len fun hx ↦ (hr.routeSteps_terminal hv hx).cells_len

theorem routeSteps_level (hr : Clean s run) (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayRouteSteps.level run v i) :=
  routeSteps_decode hi (hv.cells_height.sub hi.cells_height) fun hx ↦
    (hv.cells_height.sub (hr.routeSteps_terminal hv hx).cells_height).succ

theorem routeSteps_ratio : Clean s (ArrayRouteSteps.ratio (Γ := Γ)) :=
  ((lit 1).cast.addR budget_delta).div ((lit 1).cast.subR budget_delta)

/-- Weight the length by the ratio raised to the decoded level. -/
theorem routeSteps_step (hr : Clean s run) (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayRouteSteps.step run v i) :=
  (routeSteps_ratio.powR (hr.routeSteps_level hv hi)).mulR (hr.routeSteps_len hv hi)

theorem routeSteps_ifEq (hx : Clean s x) (hy : Clean s y) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayRouteSteps.ifEq x y i j) :=
  ifLE hx hy (ifLE hy hx hi hj) hj

/-- Check incidence on the tree segment or on the final nontrivial jump. -/
theorem routeSteps_path (hr : Clean s run) (hv : Clean s v) (hi : Clean s i)
    (ht : Clean s t) (hd : Clean s d) : Clean s (ArrayRouteSteps.path run v i t d) :=
  routeSteps_decode hi (ifLE hi.cells_height hv.cells_height (hr.cells_above hi ht) (lit 0))
    fun hx ↦ routeSteps_ifEq ht (hr.routeSteps_terminal hv hx)
      (routeSteps_ifEq hd (hr.cells_node (lit 0) hx)
        (routeSteps_ifEq hd ht (lit 0) (lit 1)) (lit 0)) (lit 0)

/-! ## Witness prices and eligibility -/

variable {radius cap : Expr Γ ℝ} {target tag : Expr Γ ℕ}

theorem witness_growthAt (hr : Clean s run) (hi : Clean s i) (hy : Clean s y)
    (hq : Clean s radius) : Clean s (ArrayWitness.growthAt run i y radius) :=
  ((lit 1).cast.addR (budget_bitsRatio (population_sites hy ((lit 256).cast.mulR hq))
    (population_sites hy (hq.div (lit 64).cast)))).addR
    (ceilLog 2 (population_raw hr hi hy (hq.div (lit 16).cast))).cast

/-- Both price branches use the same level scale. -/
theorem witness_price (hr : Clean s run) (hi : Clean s i) (hy : Clean s y)
    (hR : Clean s radius) : Clean s (ArrayWitness.price run i y radius) :=
  let q := budget_level hi
  ifLE q ((lit 64).cast.mulR hR) (q.mulR (hr.witness_growthAt hi hy q))
    (budget_farBudget q (population_raw hr hi hy ((lit 4).cast.mulR hR)))

theorem witness_both (hi : Clean s i) (hj : Clean s j) : Clean s (ArrayWitness.both i j) :=
  support_both hi hj

theorem witness_checkLevel (hr : Clean s run) (hw : Clean s w) (hy : Clean s y)
    (hi : Clean s i) (hR : Clean s radius) (hc : Clean s cap) :
    Clean s (ArrayWitness.checkLevel run w y i radius cap) :=
  ifLE hw.cells_height hi (lit 1) (ifLE hw.cells_height (hi.add budget_depth)
    ((hr.witness_price hi hy hR).indicator hc) (lit 1))

/-- Check the edge length and scan all refinement levels. -/
theorem witness_fits (hr : Clean s run) (hw : Clean s w) (hy : Clean s y)
    (hR : Clean s radius) (hc : Clean s cap) :
    Clean s (ArrayWitness.fits run w y radius cap) :=
  witness_both (hw.cells_len.indicator hc)
    (raw_levels.all (hr.outer.witness_checkLevel hw.outer hy.outer idx hR.outer hc.outer))

theorem witness_witness (hr : Clean s run) (hw : Clean s w) (hx : Clean s x)
    (hy : Clean s y) (hj : Clean s j) (hc : Clean s cap) :
    Clean s (ArrayWitness.witness run w x y j cap) :=
  witness_both (hr.cells_cell hw hy) (witness_both ((sites hy hx).cast.indicator (budget_lo hj))
    (hr.witness_fits hw hy (budget_lo hj) hc))

theorem witness_any {test : Expr Γ.indexed ℕ} (hi : Clean s i) (ht : Clean s test) :
    Clean s (ArrayWitness.any i test) :=
  (hi.all (ht.indicator (lit 0))).indicator (lit 0)

theorem witness_tagTest (ht : Clean s tag) (hj : Clean s j) :
    Clean s (ArrayWitness.tagTest tag j) :=
  ifLE ht (lit 0) (lit 1) (ifLE ht hj.succ (hj.succ.indicator ht) (lit 0))

/-- Search the dyadic bins for a witness with the given tag. -/
theorem witness_atSite (hr : Clean s run) (hw : Clean s w) (hx : Clean s x)
    (ht : Clean s target) (hg : Clean s tag) (hy : Clean s y) (hc : Clean s cap) :
    Clean s (ArrayWitness.atSite run w x target tag y cap) :=
  witness_both (hr.cells_cell ht hy) (witness_any budget_binCount
    (witness_both (witness_tagTest hg.outer idx)
      (hr.outer.witness_witness hw.outer hx.outer hy.outer idx hc.outer)))

/-- The outer site scan keeps the caller's tag and budget. -/
theorem witness_eligible (hr : Clean s run) (hw : Clean s w) (hx : Clean s x)
    (ht : Clean s target) (hg : Clean s tag) (hc : Clean s cap) :
    Clean s (ArrayWitness.eligible run w x target tag cap) :=
  witness_any siteCount (hr.outer.witness_atSite hw.outer hx.outer ht.outer hg.outer idx hc.outer)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
