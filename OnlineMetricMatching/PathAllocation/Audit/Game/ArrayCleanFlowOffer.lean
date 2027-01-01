module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanSupport
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferEdge

/-!
# Code certificates for offers and eligible routes

The menu reads use the original offer tag. The witness test uses the tag
selected by the crossing bit. Both choices are certified on every address.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {run v o y t d : Expr Γ ℕ}

theorem offerRead_site (ho : Clean s o) : Clean s (ArrayOfferRead.site o) :=
  ho.offer_row.gameInput_xs

theorem offerRead_tag (ho : Clean s o) : Clean s (ArrayOfferRead.tag o) :=
  ho.offer_crossing.ifLE (lit 0) ho.offer_tag (lit 0)

theorem offerRead_weight (hr : Clean s run) (hv : Clean s v) (ho : Clean s o) :
    Clean s (ArrayOfferRead.weight run v o) :=
  ho.offer_crossing.ifLE (lit 0)
    (hr.menu_weight ho.offerRead_site hv.cells_height ho.offer_bin ho.offer_level ho.offer_tag)
    (lit 1).cast

theorem offerRead_budgetAt (hr : Clean s run) (hv : Clean s v) (ho : Clean s o) :
    Clean s (ArrayOfferRead.budgetAt run v o) :=
  ho.offer_crossing.ifLE (lit 0)
    (hr.menu_budget ho.offerRead_site hv.cells_height ho.offer_bin ho.offer_level ho.offer_tag)
    hv.cells_height.budget_level

/-- Both event tests use the same two cell membership bits. -/
theorem offerRead_event (hr : Clean s run) (hv : Clean s v) (ho : Clean s o) (hy : Clean s y) :
    Clean s (ArrayOfferRead.event run v o y) := by
  have hp := hr.cells_cell hv ho.offerRead_site
  have hq := hr.cells_cell hv hy
  exact ho.offer_crossing.ifLE (lit 0)
    ((ho.offerRead_site.menu_inBin hy ho.offer_bin).ifLE (lit 0) (lit 0)
      (hp.ifLE (lit 0) hq (lit 1)))
    (hp.ifLE (lit 0) hq (hq.ifLE (lit 0) (lit 1) (lit 0)))

theorem offerEdge_weight (hr : Clean s run) (hv : Clean s v) (ho : Clean s o) :
    Clean s (ArrayOfferEdge.weight run v o) :=
  raw_levels.ifLE hv.cells_height (lit 0).cast (hr.offerRead_weight hv ho)

theorem offerEdge_edge (hr : Clean s run) (hv : Clean s v) (ho : Clean s o) (ht : Clean s t) :
    Clean s (ArrayOfferEdge.edge run v o t) :=
  raw_levels.ifLE hv.cells_height (lit 0)
    ((hr.support_terminal hv ht).support_both
      (hr.witness_eligible hv ho.offerRead_site ht ho.offerRead_tag (hr.offerRead_budgetAt hv ho)))

/-- Check the terminal and its extension without assuming the route is occupied. -/
theorem offerEdge_eligible (hr : Clean s run) (hv : Clean s v) (ho : Clean s o)
    (ht : Clean s t) (hd : Clean s d) : Clean s (ArrayOfferEdge.eligible run v o t d) :=
  (hr.offerEdge_edge hv ho ht).support_both (hr.support_allowed hv ht hd)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
