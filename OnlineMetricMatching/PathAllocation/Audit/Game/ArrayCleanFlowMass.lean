module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanFlowOffer
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPoint
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayFlowMass

/-!
# Code certificates for route mass and capacity margins

`flowMass_vertices` lifts the occupancy test into the summand scope.
Two applications certify the terminal and extension sums in `flowMass_pathMass`.
The two sides of `flowMass_margin` reuse the same terminal projection.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayGamePoint (Env)
open SlotCode.Clean (dense)

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {v o w d i j : Expr Γ ℕ}

theorem flowMass_keep {bit : Expr Γ ℕ} {x : Expr Γ ℝ} (hb : Clean s bit) (hx : Clean s x) :
    Clean s (ArrayFlowMass.keep bit x) :=
  hb.ifLE (lit 0) (lit 0).cast hx

variable {E : Env Γ} (h : E.Clean s)

include h

theorem flowMass_vertices {body : Expr Γ.indexed ℝ} (hb : Clean s body) :
    Clean s (ArrayFlowMass.vertices E body) :=
  h.run.support_verts.total h.outer.run.support_verts hb

theorem flowMass_decoded (hv : Clean s v) (ho : Clean s o) (hw : Clean s w) (hd : Clean s d) :
    Clean s (ArrayFlowMass.decoded E v o w d) :=
  flowMass_keep (h.run.offerEdge_eligible hv ho hw hd)
    (((lit 2).cast.mulR (h.run.offerEdge_weight hv ho)).mulR (h.route hv ho hw hd))

/-- The outer index is the terminal and the inner index is its extension. -/
theorem flowMass_pathMass (hv : Clean s v) (ho : Clean s o) (hi : Clean s i) :
    Clean s (ArrayFlowMass.pathMass E v o i) :=
  flowMass_vertices h (flowMass_vertices h.outer
    (flowMass_keep (h.outer.outer.run.routeSteps_path hv.outer.outer hi.outer.outer idx.outer idx)
      (flowMass_decoded h.outer.outer hv.outer.outer ho.outer.outer idx.outer idx)))

theorem flowMass_through (hv : Clean s v) (ho : Clean s o) (hw : Clean s w) :
    Clean s (ArrayFlowMass.through E v o w) :=
  flowMass_vertices h (flowMass_decoded h.outer hv.outer ho.outer hw.outer idx)

theorem flowMass_supply (ho : Clean s o) (hv : Clean s v) :
    Clean s (ArrayFlowMass.supply E o v) :=
  ((lit 2).cast.mulR (h.run.offerRead_weight hv ho)).mulR
    ((dense siteCount).total (dense siteCount)
      ((h.outer.common ho.outer.offer_row idx).mulR
        (h.outer.run.offerRead_event hv.outer ho.outer idx).cast))

theorem flowMass_tail (hw : Clean s w) (hj : Clean s j) :
    Clean s (ArrayFlowMass.tail E w j) :=
  (h.run.counts_counts h.rows hw).total (h.outer.run.counts_counts h.outer.rows hw.outer)
    ((h.outer.count hw.outer idx).mulR (idx.ifLE hj.outer (lit 0) (lit 1)).cast)

theorem flowMass_demand (hw : Clean s w) : Clean s (ArrayFlowMass.demand E w) :=
  raw_levels.ifLE hw.cells_height (gameInput_m.cast.subR h.rows.cast)
    ((dense gameInput_m).total (dense gameInput_m) (flowMass_tail h.outer hw.outer idx))

/-- Certify both the terminal and the offer margin at the padded column. -/
theorem flowMass_margin (hv : Clean s v) (hj : Clean s j) :
    Clean s (ArrayFlowMass.margin E v j) := by
  have hw := hj.sub h.rows.offer_code.size
  exact h.rows.offer_code.size.ifLE hj
    ((h.rows.offer_code.total h.outer.rows.offer_code
      (flowMass_through h.outer hv.outer idx hw.outer)).subR (flowMass_demand h hw))
    ((flowMass_vertices h (flowMass_through h.outer hv.outer hj.outer idx)).subR
      (flowMass_supply h hj hv))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
