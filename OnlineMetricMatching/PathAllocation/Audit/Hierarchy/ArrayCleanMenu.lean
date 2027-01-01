module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanBudget
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanRaw
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayMenuSum

/-!
# Clean population scans and menu entries

The distance scan and both name comparisons keep the surrounding scope.
One proof of the quoted entry supplies both coordinates in the menu sum.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {run i j h x y a : Expr Γ ℕ} {R : Expr Γ ℝ}

/-! ## Population scans -/

theorem population_distance (hx : Clean s x) : Clean s (ArrayPopulation.distance x) :=
  (sites hx.outer idx).cast

theorem population_rawPair (hr : Clean s run) (hi : Clean s i) :
    Clean s (ArrayPopulation.rawPair run i) :=
  raw_sameRaw hr.outer.outer hi.outer.outer idx.outer idx

theorem population_refinedPair (hr : Clean s run) (hi : Clean s i) :
    Clean s (ArrayPopulation.refinedPair run i) :=
  raw_sameRefined hr.outer.outer hi.outer.outer idx.outer idx

theorem population_target (hr : Clean s run) (hi : Clean s i) (hy : Clean s y) :
    Clean s (ArrayPopulation.target run i y) :=
  raw_sameRefined hr.outer hi.outer idx hy.outer

theorem population_sites (hx : Clean s x) (hR : Clean s R) :
    Clean s (ArrayPopulation.sites x R) :=
  names_sites siteCount (population_distance hx) hR

theorem population_raw (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R) :
    Clean s (ArrayPopulation.raw run i x R) :=
  names_distinct siteCount (population_distance hx) hR (population_rawPair hr hi)

theorem population_refined (hr : Clean s run) (hi : Clean s i) (hx : Clean s x)
    (hR : Clean s R) : Clean s (ArrayPopulation.refined run i x R) :=
  names_distinct siteCount (population_distance hx) hR (population_refinedPair hr hi)

theorem population_uniform (hr : Clean s run) (hi : Clean s i) (hx : Clean s x)
    (hy : Clean s y) (hR : Clean s R) : Clean s (ArrayPopulation.uniform run i x y R) :=
  names_uniform siteCount (population_distance hx) hR (population_refinedPair hr hi)
    (population_target hr hi hy)

theorem population_near (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R) :
    Clean s (ArrayPopulation.near run i x R) :=
  budget_nearBudget (budget_level hi) hR
    (population_sites hx ((lit 512).cast.mulR (budget_level hi)))
    (population_sites hx ((budget_level hi).div (lit 512).cast))
    (population_raw hr hi hx ((budget_level hi).div (lit 8).cast))

theorem population_far (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R) :
    Clean s (ArrayPopulation.far run i x R) :=
  budget_farBudget (budget_level hi) (population_raw hr hi hx ((lit 8).cast.mulR hR))

theorem population_split (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R) :
    Clean s (ArrayPopulation.split run i x R) :=
  (lit 2).indicator (population_refined hr hi hx ((lit 2).cast.mulR hR))

/-! ## Eligibility and quoting -/

theorem menu_inBin (hx : Clean s x) (hy : Clean s y) (ha : Clean s a) :
    Clean s (ArrayMenu.inBin x y a) :=
  ifLE (budget_lo ha) (sites hx hy).cast
    (ifLE ((lit 2).cast.mulR (budget_lo ha)) (sites hx hy).cast (lit 0) (lit 1)) (lit 0)

theorem menu_below (hi : Clean s i) (hj : Clean s j) : Clean s (ArrayMenu.below i j) :=
  ifLE hi hj (lit 0) (hi.indicator (hj.add budget_depth))

theorem menu_allowed (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a)
    (hj : Clean s j) (hh : Clean s h) : Clean s (ArrayMenu.allowed run x i a j h) :=
  ifLE (budget_lo ha) (budget_lo hh)
    (ifLE ((budget_level hj).div (lit 64).cast) (budget_lo hh) (lit 0)
      (population_split hr hi hx (budget_lo hh))) (lit 0)

theorem menu_part (w : Bool) {p q : Expr Γ ℝ} (hp : Clean s p) (hq : Clean s q) :
    Clean s (ArrayMenu.part w (p, q)) := by
  cases w
  · exact hq
  · exact hp

theorem menu_quote (w : Bool) {p q : Expr Γ ℝ} (hi : Clean s i) (ha : Clean s a)
    (hp : Clean s p) (hq : Clean s q) : Clean s (ArrayMenu.quote w i a p q) :=
  ifLE (lit 1) ha
    (ifLE (budget_level hi) hq (menu_part w hp hq) (menu_part w (lit 0).cast (budget_level hi)))
    (menu_part w (lit 0).cast (budget_level hi))

theorem menu_entry (w : Bool) (hr : Clean s run) (hx : Clean s x) (hi : Clean s i)
    (ha : Clean s a) (hj : Clean s j) (hh : Clean s h) :
    Clean s (ArrayMenu.entry w run x i a j h) :=
  ifLE hh (lit 0)
    (menu_quote w hi (menu_below hi hj) (budget_nearWeight (budget_lo ha) (budget_level hj))
      (population_near hr hj hx (budget_lo ha)))
    (menu_quote w hi (ifLE (lit 1) (menu_below hi hj)
      (menu_allowed hr hx hi ha hj hh.pred) (lit 0))
      (budget_farWeight (budget_lo ha) (budget_lo hh.pred))
      (population_far hr hj hx (budget_lo hh.pred)))

theorem menu_weight (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a)
    (hj : Clean s j) (hh : Clean s h) : Clean s (ArrayMenu.weight run x i a j h) :=
  menu_entry true hr hx hi ha hj hh

theorem menu_budget (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a)
    (hj : Clean s j) (hh : Clean s h) : Clean s (ArrayMenu.budget run x i a j h) :=
  menu_entry false hr hx hi ha hj hh

/-! ## Sum over levels and options -/

theorem menu_product (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a)
    (hj : Clean s j) (hh : Clean s h) : Clean s (ArrayMenu.product run x i a j h) :=
  (menu_weight hr hx hi ha hj hh).mulR (menu_budget hr hx hi ha hj hh)

theorem menu_options (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a)
    (hj : Clean s j) : Clean s (ArrayMenu.options run x i a j) :=
  (menu_product hr hx hi ha hj (lit 0)).addR
    (budget_binCount.sum (menu_product hr.outer hx.outer hi.outer ha.outer hj.outer idx.succ))

theorem menu_choices (hr : Clean s run) (hx : Clean s x) (hi : Clean s i) (ha : Clean s a) :
    Clean s (ArrayMenu.choices run x i a) :=
  raw_levels.sum (menu_options hr.outer hx.outer hi.outer ha.outer idx)

theorem menu_F (hr : Clean s run) (hx : Clean s x) (ha : Clean s a) :
    Clean s (ArrayMenu.F run x a) :=
  raw_levels.sum (menu_choices hr.outer hx.outer idx ha.outer)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
