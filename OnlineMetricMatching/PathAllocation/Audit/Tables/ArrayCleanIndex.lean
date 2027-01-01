module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExprControls
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanBudget
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanRawCells
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanSlots
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayCounts
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferIndex
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportSlots

/-!
# Code certificates for sampled game inputs and indices

`counts_counts`, `support_verts`, `support_edges` and `offer_code` certify both the
size and the occupancy test of each layout. All inputs, including the run and
row indices, are expressions in the ambient scope. The mark and inventory
reads use computed table addresses, so no named scalar slots are required.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {run rows v x i : Expr Γ ℕ}

section GameInput

theorem gameInput_m : Clean s (ArrayGameInput.m (Γ := Γ)) := m.mul controls_M

/-- Compare the supplied site to the site of a copy. -/
theorem gameInput_atSite (hx : Clean s x) (hi : Clean s i) :
    Clean s (ArrayGameInput.atSite x i) :=
  ifLE hx hi.siteIndex (hi.siteIndex.indicator hx) (lit 0)

/-- Count copies in the indexed scope and rescale the sum. -/
theorem gameInput_cap (hx : Clean s x) : Clean s (ArrayGameInput.cap x) :=
  controls_M.mul (m.sumN (hx.outer.gameInput_atSite idx))

theorem gameInput_row (hi : Clean s i) : Clean s (ArrayGameInput.row i) :=
  hi.divN controls_M

theorem gameInput_xs (hi : Clean s i) : Clean s (ArrayGameInput.xs i) :=
  hi.gameInput_row.request.siteIndex

/-- Certify both the initial reciprocal and the stored mark. -/
theorem gameInput_mark (hr : Clean s run) (hi : Clean s i) :
    Clean s (ArrayGameInput.mark run i) :=
  ifLE hr (lit 0) k.controls_reciprocal (table ℝ ((lit 8).add hi.gameInput_row))

theorem gameInput_pooled (hx : Clean s x) : Clean s (ArrayGameInput.pooled x) :=
  table ℕ ((((lit 8).add k).add ((lit 2).mul controls_P)).add hx)

theorem gameInput_live (hx : Clean s x) : Clean s (ArrayGameInput.live x) :=
  (lit 1).indicator hx.gameInput_pooled

theorem gameInput_z (hx : Clean s x) : Clean s (ArrayGameInput.z x) :=
  hx.gameInput_pooled.cast.div controls_G.cast

end GameInput

section Cells

theorem counts_contribution (hr : Clean s run) (hv : Clean s v) (hx : Clean s x) :
    Clean s (ArrayCounts.contribution run v x) :=
  ifLE (lit 1) (hr.cells_cell hv hx) hx.gameInput_cap (lit 0)

/-- The membership test and the capacity read share the same site index. -/
theorem counts_cellCap (hr : Clean s run) (hv : Clean s v) :
    Clean s (ArrayCounts.cellCap run v) :=
  siteCount.sumN (hr.outer.counts_contribution hv.outer idx)

theorem counts_outside (hr : Clean s run) (hv : Clean s v) :
    Clean s (ArrayCounts.outside run v) :=
  gameInput_m.sub (hr.counts_cellCap hv)

/-- Test both row constraints at any clean candidate count. -/
theorem counts_counts (hr : Clean s run) (hn : Clean s rows) (hv : Clean s v) :
    (ArrayCounts.counts run rows v).Clean s where
  size := (hr.counts_cellCap hv).succ
  active hi :=
    let used := (hr.counts_cellCap hv).sub hi
    ifLE used hn ((hn.sub used).indicator (hr.counts_outside hv)) (lit 0)

/-- Vertex occupancy keeps the canonical addresses. -/
theorem support_verts (hr : Clean s run) : (ArraySupport.verts run).Clean s where
  size := cells_size
  active hi := hr.cells_active hi

/-- Edge occupancy additionally excludes the root. -/
theorem support_edges (hr : Clean s run) : (ArraySupport.edges run).Clean s where
  size := cells_size
  active hi := hr.cells_nonroot hi

end Cells

section Offers

variable {r stride c d l h : Expr Γ ℕ}

theorem offer_binWidth : Clean s (ArrayOfferIndex.binWidth (Γ := Γ)) := budget_binCount

theorem offer_optionWidth : Clean s (ArrayOfferIndex.optionWidth (Γ := Γ)) :=
  offer_binWidth.succ

theorem offer_levelWidth : Clean s (ArrayOfferIndex.levelWidth (Γ := Γ)) := topLevel.succ

theorem offer_choiceWidth : Clean s (ArrayOfferIndex.choiceWidth (Γ := Γ)) :=
  offer_levelWidth.mul offer_optionWidth

theorem offer_localWidth : Clean s (ArrayOfferIndex.localWidth (Γ := Γ)) :=
  (lit 1).add (offer_binWidth.mul offer_choiceWidth)

theorem offer_width (hn : Clean s rows) : Clean s (ArrayOfferIndex.width rows) :=
  hn.mul offer_localWidth

/-- Dense offer layout within one row. -/
theorem offer_localCode : (ArrayOfferIndex.localCode (Γ := Γ)).Clean s :=
  SlotCode.Clean.dense offer_localWidth

/-- Dense layout of all offers across the supplied rows. -/
theorem offer_code (hn : Clean s rows) : (ArrayOfferIndex.code rows).Clean s :=
  SlotCode.Clean.dense hn.offer_width

theorem offer_row (hi : Clean s i) : Clean s (ArrayOfferIndex.row i) :=
  hi.head offer_localWidth

theorem offer_toLocal (hi : Clean s i) : Clean s (ArrayOfferIndex.toLocal i) :=
  hi.tail offer_localWidth

theorem offer_crossing (hi : Clean s i) : Clean s (ArrayOfferIndex.crossing i) :=
  ifLE hi.offer_toLocal (lit 0) (lit 1) (lit 0)

theorem offer_bin (hi : Clean s i) : Clean s (ArrayOfferIndex.bin i) :=
  hi.offer_toLocal.pred.head offer_choiceWidth

theorem offer_choice (hi : Clean s i) : Clean s (ArrayOfferIndex.choice i) :=
  hi.offer_toLocal.pred.tail offer_choiceWidth

theorem offer_level (hi : Clean s i) : Clean s (ArrayOfferIndex.level i) :=
  hi.offer_choice.head offer_optionWidth

theorem offer_tag (hi : Clean s i) : Clean s (ArrayOfferIndex.tag i) :=
  hi.offer_choice.tail offer_optionWidth

theorem offer_pair (hr : Clean s r) (hw : Clean s stride) (hc : Clean s c) :
    Clean s (ArrayOfferIndex.pair r stride c) :=
  (hr.mul hw).add hc

theorem offer_toFull (hr : Clean s r) (hc : Clean s c) :
    Clean s (ArrayOfferIndex.toFull r c) :=
  hr.offer_pair offer_localWidth hc

/-- The crossing occupies the first slot in each row. -/
theorem offer_encodeCross (hr : Clean s r) : Clean s (ArrayOfferIndex.encodeCross r) :=
  hr.offer_toFull (lit 0)

theorem offer_encodeLocal (hd : Clean s d) (hl : Clean s l) (hh : Clean s h) :
    Clean s (ArrayOfferIndex.encodeLocal d l h) :=
  (hd.offer_pair offer_choiceWidth (hl.offer_pair offer_optionWidth hh)).succ

/-- Assemble the full noncrossing offer key. -/
theorem offer_encode (hr : Clean s r) (hd : Clean s d) (hl : Clean s l) (hh : Clean s h) :
    Clean s (ArrayOfferIndex.encode r d l h) :=
  hr.offer_toFull (hd.offer_encodeLocal hl hh)

end Offers

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
