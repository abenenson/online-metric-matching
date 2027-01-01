module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPoint
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanAtomPacket
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayMatrixPacket

/-!
# Code certificates for matrix penalties

`matrix_packet` covers all six fields at any key. Each test certifies both branches,
including the code for addresses outside the occupied part of the matrix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayGamePoint (Env)
open ArrayAtom (Packet)
open ArrayMatrixPacket
open SlotCode.Clean (dense)

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {E : Env Γ}
  {v r x i d key : Expr Γ ℕ}

/-- The count sum uses the active test in the scope of its summand. -/
theorem matrix_gap (h : E.Clean s) (hv : Clean s v) (hr : Clean s r) (hx : Clean s x) :
    Clean s (gap E v r x) :=
  ((counts_counts h.run h.rows hv).total
    (counts_counts h.outer.run h.outer.rows hv.outer)
    (h.outer.branch hv.outer hr.outer idx hx.outer)).subR (h.common hr hx)

theorem matrix_overSites {f : Expr Γ.indexed ℝ} (hf : Clean s f) :
    Clean s (overSites f) :=
  (dense siteCount).total (dense siteCount) hf

theorem matrix_row (h : E.Clean s) (hv : Clean s v) (hi : Clean s i) (hr : Clean s r) :
    Clean s (row E v i r) :=
  (matrix_overSites (h.outer.branch hv.outer hr.outer hi.outer idx)).subR (h.count hv hi)

theorem matrix_leaf (h : E.Clean s) (hv : Clean s v) (hi : Clean s i) (hx : Clean s x) :
    Clean s (leaf E v i x) :=
  (dense h.rows).total (dense h.outer.rows) (h.outer.branch hv.outer idx hi.outer hx.outer)

theorem matrix_site (h : E.Clean s) (hv : Clean s v) (hi : Clean s i) (hx : Clean s x) :
    Clean s (site E v i x) :=
  (matrix_leaf h hv hi hx).subR ((gameInput_cap hx).cast.mulR (h.count hv hi))

theorem matrix_side {a b : Expr Γ ℝ} (hd : Clean s d) (ha : Clean s a) (hb : Clean s b) :
    Clean s (side d a b) :=
  hd.ifLE (lit 0) hb ha

theorem matrix_mask (h : E.Clean s) (hv : Clean s v) (hd : Clean s d) (hx : Clean s x) :
    Clean s (mask E v d x) :=
  let hc := (cells_cell h.run hv hx).cast
  matrix_side hd hc ((lit 1).cast.subR hc)

/-- The group and its complement use the same count and site mass. -/
theorem matrix_group (h : E.Clean s) (hv : Clean s v) (hi : Clean s i) (hd : Clean s d) :
    Clean s (group E v i d) :=
  let used := (counts_cellCap h.run hv).cast.subR hi.cast
  let quota := matrix_side hd used (h.rows.cast.subR used)
  let mass := matrix_leaf h.outer hv.outer hi.outer idx
  (matrix_overSites (mass.mulR (matrix_mask h.outer hv.outer hd.outer idx))).subR
    (quota.mulR (h.count hv hi))

theorem matrix_gapPacket (h : E.Clean s) (hv : Clean s v) (hr : Clean s r) (hx : Clean s x) :
    Packet.Clean s (gapPacket E v r x) :=
  .negAbs (h.rows.cast.mulR controls_B₁.cast) (matrix_gap h hv hr hx)

/-- Certify the row equality and the site and group upper bounds together. -/
theorem matrix_testPacket (h : E.Clean s) (hv : Clean s v) (hi : Clean s i)
    (hk : Clean s key) : Packet.Clean s (testPacket E v i key) :=
  let afterRows := hk.sub h.rows
  .ifLE h.rows hk
    (.ifLE siteCount afterRows
      (.negPos controls_B₂.cast (matrix_group h hv hi (afterRows.sub siteCount)))
      (.negPos controls_B₂.cast (matrix_site h hv hi afterRows)))
    (.negAbs controls_B₂.cast (matrix_row h hv hi hk))

theorem matrix_gapWidth (h : E.Clean s) : Clean s (gapWidth E) :=
  h.rows.mul siteCount

theorem matrix_boundary (h : E.Clean s) : Clean s (boundary E) :=
  h.run.support_edges.size.mul (matrix_gapWidth h)

theorem matrix_packedTests (h : E.Clean s) (hk : Clean s key) :
    Packet.Clean s (packedTests E key) :=
  let stride := matrixWidth h.rows siteCount gameInput_m
  let tests := (atomTests h.rows siteCount).size
  let col := hk.tail stride
  matrix_testPacket h (hk.head stride) (col.head tests) (col.tail tests)

/-- Every field of the matrix packet has tame code and direct real writes. -/
theorem matrix_packet (h : E.Clean s) (hk : Clean s key) :
    Packet.Clean s (packet E key) :=
  let cut := matrix_boundary h
  let width := matrix_gapWidth h
  let col := hk.tail width
  .ifLE cut hk (matrix_packedTests h (hk.sub cut))
    (matrix_gapPacket h (hk.head width) (col.head siteCount) (col.tail siteCount))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
