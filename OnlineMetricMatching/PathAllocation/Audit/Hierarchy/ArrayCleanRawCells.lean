module

public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanRaw
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCells

/-!
# Clean occupied-cell expressions

The node scan and membership test share the refined-name comparison.
The distance sum reads only the level index and the outer keys, so each
edge contribution is independent of the running real sum.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {r h x j v w : Expr Γ ℕ}

/-- Reserve one row per level and one for the root. -/
theorem cells_size : Clean s (ArrayCells.size (Γ := Γ)) :=
  raw_levels.succ.mul siteCount

/-- Decode the row by the site count. -/
theorem cells_height (hv : Clean s v) : Clean s (ArrayCells.height v) :=
  hv.divN siteCount

/-- Decode the site column. -/
theorem cells_representative (hv : Clean s v) : Clean s (ArrayCells.representative v) :=
  hv.modN siteCount

/-- Keep the smaller site number when the refined names agree. -/
theorem cells_update (hr : Clean s r) (hh : Clean s h) (hx : Clean s x) (hj : Clean s j)
    (hv : Clean s v) : Clean s (ArrayCells.update r h x j v) :=
  ifLE (lit 1) (hr.raw_sameRefined hh hj hx) (hj.smaller hv) hv

/-- Scan for the first site in a cell. -/
theorem cells_first (hr : Clean s r) (hh : Clean s h) (hx : Clean s x) :
    Clean s (ArrayCells.first r h x) :=
  siteCount.foldN hx ((hr.lift ℕ).cells_update (hh.lift ℕ) (hx.lift ℕ) (index ℕ) (acc ℕ))

/-- Encode the node at the supplied level. -/
theorem cells_node (hr : Clean s r) (hh : Clean s h) (hx : Clean s x) :
    Clean s (ArrayCells.node r h x) :=
  (hh.mul siteCount).add (hr.cells_first hh hx)

/-- Test whether a key is its own canonical address. -/
theorem cells_active (hr : Clean s r) (hv : Clean s v) : Clean s (ArrayCells.active r v) := by
  have hc := hr.cells_node hv.cells_height hv.cells_representative
  exact ifLE hv hc (hc.indicator hv) (lit 0)

/-- Exclude the root row from the activity test. -/
theorem cells_nonroot (hr : Clean s r) (hv : Clean s v) :
    Clean s (ArrayCells.nonroot r v) :=
  ifLE raw_levels hv.cells_height (lit 0) (hr.cells_active hv)

/-- Look up the enclosing node, capping the row at the root. -/
theorem cells_parent (hr : Clean s r) (hv : Clean s v) : Clean s (ArrayCells.parent r v) :=
  hr.cells_node (hv.cells_height.succ.smaller raw_levels) hv.cells_representative

/-- Test site membership by the representative's refined name. -/
theorem cells_cell (hr : Clean s r) (hv : Clean s v) (hx : Clean s x) :
    Clean s (ArrayCells.cell r v x) :=
  hr.raw_sameRefined hv.cells_height hx hv.cells_representative

/-- Test ancestry by height and membership. -/
theorem cells_above (hr : Clean s r) (hv : Clean s v) (hw : Clean s w) :
    Clean s (ArrayCells.above r v w) :=
  ifLE hw.cells_height hv.cells_height (hr.cells_cell hv hw.cells_representative) (lit 0)

/-- Read the edge length at the decoded height. -/
theorem cells_len (hv : Clean s v) : Clean s (ArrayCells.len v) :=
  (lit 4).cast.powR hv.cells_height

/-- Count the path edges at one level. -/
theorem cells_edges (hr : Clean s r) (hv : Clean s v) (hw : Clean s w) (hj : Clean s j) :
    Clean s (ArrayCells.edges r v w j) :=
  ifLE hv.cells_height hj
    (ifLE hw.cells_height hj
      (ifLE (lit 1) (hr.raw_sameRefined hj hv.cells_representative hw.cells_representative)
        (lit 0) (lit 2)) (lit 1))
    (ifLE hw.cells_height hj (lit 1) (lit 0))

/-- Sum the edge counts weighted by their level lengths. -/
theorem cells_distance (hr : Clean s r) (hv : Clean s v) (hw : Clean s w) :
    Clean s (ArrayCells.distance r v w) :=
  raw_levels.sum (((lit 4).cast.powR idx).mulR (hr.outer.cells_edges hv.outer hw.outer idx).cast)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
