module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanIndex
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanSlotsGame
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePoint

/-!
# Code certificates for a sampled game point

The environment carries certificates for the two input expressions and the
selected mode. A coordinate uses the fiber at its row twice, once in the
caller and once under the normalization sum.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env

open LocalArrays
open LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ]

/-- The input certificates for reading a point, independent of its weights. -/
structure Clean (s : ℕ) (E : Env Γ) : Prop where
  run : LocalArrays.Clean s E.run
  rows : LocalArrays.Clean s E.rows
  mode : E.mode.Clean s

namespace Clean

variable {s : ℕ} {E : Env Γ} (h : Clean s E)
  {r i x v o w d : Expr Γ ℕ}

include h

theorem outer : Clean s E.outer := ⟨h.run.outer, h.rows.outer, h.mode.outer⟩

theorem blocks : E.blocks.Clean s :=
  LocalArrays.Clean.blocks h.run.support_verts h.rows.offer_code h.rows

theorem fiber (hr : LocalArrays.Clean s r) : (E.fiber r).Clean s :=
  entryFiber h.run.support_verts (counts := ArrayCounts.counts E.run E.rows)
    (fun hj ↦ counts_counts h.run h.rows hj) h.rows siteCount hr

theorem entries : E.entries.Clean s :=
  LocalArrays.Clean.entries h.run.support_verts h.rows.offer_code
    (counts := ArrayCounts.counts E.run E.rows) (fun hj ↦ counts_counts h.run h.rows hj)
    h.rows siteCount gameInput_m

theorem stride : LocalArrays.Clean s E.stride :=
  entryWidth h.run.support_verts siteCount gameInput_m

/-- Certify a read in mixed, uniform or probe mode. -/
theorem coord (hr : LocalArrays.Clean s r) (hi : LocalArrays.Clean s i) :
    LocalArrays.Clean s (E.coord r i) :=
  read h.mode (baseE 0) h.stride hr hi (h.fiber hr) (h.outer.fiber hr.outer)

theorem sign (hv : LocalArrays.Clean s v) (hi : LocalArrays.Clean s i) :
    LocalArrays.Clean s (E.sign v i) :=
  h.coord (entryPrice hv) hi

theorem common (hr : LocalArrays.Clean s r) (hx : LocalArrays.Clean s x) :
    LocalArrays.Clean s (E.common r x) :=
  h.coord (entryCommon h.run.support_verts hr) hx

theorem count (hv : LocalArrays.Clean s v) (hi : LocalArrays.Clean s i) :
    LocalArrays.Clean s (E.count v i) :=
  h.coord (entryCount h.run.support_verts h.rows hv) hi

theorem branch (hv : LocalArrays.Clean s v) (hr : LocalArrays.Clean s r)
    (hi : LocalArrays.Clean s i) (hx : LocalArrays.Clean s x) :
    LocalArrays.Clean s (E.branch v r i x) :=
  h.coord (entryBranch h.run.support_verts h.rows hv hr) (branchCoord siteCount hi hx)

theorem route (hv : LocalArrays.Clean s v) (ho : LocalArrays.Clean s o)
    (hw : LocalArrays.Clean s w) (hd : LocalArrays.Clean s d) :
    LocalArrays.Clean s (E.route v o w d) :=
  h.coord (entryRoute h.run.support_verts h.rows.offer_code h.rows hv ho)
    (routeCoord h.run.support_verts hw hd)

end Clean
end OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env
