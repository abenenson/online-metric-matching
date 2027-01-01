module

public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSitesSearch
public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayLabelProgram

/-!
# Clean label selection and reconciliation

The two rank scans and the inverse search work in any ambient scope.
At the command boundary the row, round and fill counters all lie below
scratch slot four. This gives `CleanCmd.labelInit` and `CleanCmd.labelCommand`
without any assumptions on the contents of the tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open ArrayLayout (rowSlot roundSlot fillSlot)

namespace Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {i j x y : Expr Γ ℕ}

/-- Test equality by two comparisons, sharing the negative branch. -/
theorem labelIfEq (hi : Clean s i) (hj : Clean s j) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayLabelRead.ifEq i j x y) :=
  ifLE hi hj (ifLE hj hi hx hy) hy

/-- Count only strictly ordered pairs with matching sites. -/
theorem labelOrdered (hi : Clean s i) (hj : Clean s j) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayLabelRead.ordered i j x y) :=
  ifLE hj hi (lit 0) (hx.labelIfEq hy (lit 1) (lit 0))

/-- Scan older tokens at the current site. -/
theorem labelEarlier (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayLabelRead.earlier i j) :=
  hi.sumN (hj.outer.labelOrdered idx (lookup ℕ 8 idx) (lookup ℕ 8 hj.outer))

/-- Scan lower numbered copies at the same site. -/
theorem labelRank (hi : Clean s i) : Clean s (ArrayLabelRead.rank i) :=
  m.sumN (idx.labelOrdered hi.outer idx.siteIndex hi.outer.siteIndex)

/-- Pick the first matching copy, with an explicit fallback. -/
theorem labels (hi : Clean s i) (hx : Clean s x) (hj : Clean s j) :
    Clean s (ArrayLabelRead.labels i x j) :=
  m.first hx (idx.siteIndex.labelIfEq (lookup ℕ 8 hj.outer)
    (idx.labelRank.labelIfEq (hi.labelEarlier hj).outer (lit 1) (lit 0)) (lit 0))

/-- The search code needs no bijectivity hypothesis. -/
theorem labelInverse (hj : Clean s j) : Clean s (ArrayLabelRead.inverse j) :=
  m.first hj ((lookup ℕ 13 idx).labelIfEq hj.outer (lit 1) (lit 0))

/-- Exchange the inputs before looking up the forward image. -/
theorem labelSwap (hi : Clean s i) (hj : Clean s j) (hx : Clean s x) :
    Clean s (ArrayLabelRead.swap i j x) :=
  lookup ℕ 13 (hx.labelIfEq hi hj.labelInverse (hx.labelIfEq hj.labelInverse hi hx))

/-- Read the length held fixed during reconciliation. -/
theorem remapLength (hr : rowSlot < s) : Clean s ArrayRemap.lengthE :=
  scalar hr

/-- Locate the pair at the current round. -/
theorem remapPosition (hr : roundSlot < s) : Clean s ArrayRemap.position :=
  (remapLength (lt_trans (by decide : rowSlot < roundSlot) hr)).sub (scalar hr)

/-- Compute the new map at the inner fill counter. -/
theorem remapValue (hf : fillSlot < s) : Clean s ArrayRemap.value := by
  have hp := remapPosition (lt_trans (by decide : roundSlot < fillSlot) hf)
  exact (lookup ℕ 11 hp).labelSwap (lookup ℕ 9 hp.pred) (scalar hf)

/-- Include the newest token. -/
theorem labelCount (hr : rowSlot < s) : Clean s ArrayLabelProgram.count :=
  (remapLength hr).succ

/-- Label the token at the fill counter. -/
theorem label (hf : fillSlot < s) : Clean s ArrayLabelProgram.label :=
  (labelCount (lt_trans (by decide : rowSlot < fillSlot) hf)).labels (lit 0) (scalar hf)

/-- Read the old physical map at the forward image. -/
theorem labelImage (hf : fillSlot < s) : Clean s ArrayLabelProgram.image :=
  lookup ℕ 10 (lookup ℕ 13 (scalar hf))

/-- Read the first virtual label through the installed physical map. -/
theorem labelNewest : Clean s ArrayLabelProgram.newest :=
  lookup ℕ 10 (lookup ℕ 9 (lit 0))

end Clean

namespace CleanCmd

open Clean

private theorem fill_lt : fillSlot < 4 := by decide
private theorem row_lt : rowSlot < 4 := by decide

/-- Initialize the forward map to the identity. -/
theorem remapStart : CleanCmd ArrayRemap.start :=
  fill (baseE 13) m (scalar fill_lt) fill_lt

/-- Compute all swapped images before replacing the forward map. -/
theorem remapStep : CleanCmd ArrayRemap.step :=
  (fill (baseE 14) m (remapValue fill_lt) fill_lt).seq
    (copySlice (baseE 13) (baseE 14) m fill_lt)

/-- Traverse the old pairs to reconcile the two label vectors. -/
theorem remapCommand : CleanCmd ArrayRemap.command :=
  remapStart.seq (traverse (remapLength row_lt) roundSlot remapStep)

/-- Initialize the physical map. -/
theorem labelInit : CleanCmd ArrayLabelProgram.init :=
  fill (baseE 10) m (scalar fill_lt) fill_lt

/-- Stage the new labels and the composed physical map. -/
theorem labelPrepare : CleanCmd ArrayLabelProgram.prepare :=
  (fill (baseE 11) (labelCount row_lt) (label fill_lt) fill_lt).seq
    (remapCommand.seq (fill (baseE 12) m (labelImage fill_lt) fill_lt))

/-- Install the occupied prefix and the entire physical map. -/
theorem labelInstall : CleanCmd ArrayLabelProgram.install :=
  (copySlice (baseE 9) (baseE 11) (labelCount row_lt) fill_lt).seq
    (copySlice (baseE 10) (baseE 12) m fill_lt)

/-- Reconcile and install both arrays, then return the newest physical label. -/
theorem labelCommand : CleanCmd ArrayLabelProgram.command :=
  labelPrepare.seq (labelInstall.seq (assign (labelNewest (s := 4)) roundSlot))

end CleanCmd
end OnlineMetricMatching.PathAllocation.LocalArrays
