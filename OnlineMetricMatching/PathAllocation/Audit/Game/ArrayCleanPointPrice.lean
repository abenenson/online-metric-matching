module

public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPoint
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSitesSearch
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePriceReply

/-!
# Code certificates for prices and the service reply

The price sum lifts the point under a vertex index. The minimum search
performs a separate lift for its site index and reuses the slope certificate
to compare candidates.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env.Clean

open LocalArrays
open LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {E : Env Γ} (h : Clean s E)
  {v w x : Expr Γ ℕ}

include h

theorem increment (hv : LocalArrays.Clean s v) (hw : LocalArrays.Clean s w) :
    LocalArrays.Clean s (ArrayGamePrice.increment E v w) :=
  raw_levels.ifLE hw.cells_height (lit 0).cast
    ((h.run.cells_above hw hv).ifLE (lit 0) (lit 0).cast
      (hw.cells_len.mulR ((h.sign hw (lit 1)).subR (h.sign hw (lit 0)))))

theorem price (hv : LocalArrays.Clean s v) : LocalArrays.Clean s (ArrayGamePrice.price E v) :=
  h.run.support_verts.total h.outer.run.support_verts (h.outer.increment hv.outer idx)

theorem leaf (hx : LocalArrays.Clean s x) : LocalArrays.Clean s (ArrayGamePrice.leaf E x) :=
  h.run.cells_node (lit 0) hx

theorem lastRow : LocalArrays.Clean s (ArrayGamePrice.lastRow E) := h.rows.pred

theorem slope (hx : LocalArrays.Clean s x) : LocalArrays.Clean s (ArrayGamePrice.slope E x) :=
  (h.price (h.leaf hx)).addR
    ((h.run.cells_distance (h.leaf h.lastRow.gameInput_xs) (h.leaf hx)).div (lit 2).cast)

/-- The search needs only the code certificates, even when no site is live. -/
theorem reply : LocalArrays.Clean s (ArrayGamePrice.reply E) :=
  siteCount.minimum (gameInput_live idx) (h.outer.slope idx)

end OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env.Clean
