module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanRaw
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanRows
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTests
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleScans
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleRepair

/-!
# Clean ensemble searches and repairs

`ensembleTotal` and `ensembleExtreme` compose in any surrounding scope.
In `ensembleLeaf` the outer index names a site and the inner index a height.
`CleanCmd.ensemblePrepare` specializes the searches to the transfer frame
and covers both orientations of the two moves.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {r b n h x y i j : Expr Γ ℕ}

/-- Above the root, return the constant success bit. -/
theorem ensembleSame (hr : Clean s r) (hh : Clean s h) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayEnsembleTests.same r h x y) :=
  ifLE raw_levels hh (lit 1) (hr.raw_sameRefined hh hx hy)

/-- The separating height is a natural accumulator. -/
theorem ensembleSplit (hr : Clean s r) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayEnsembleTests.split r x y) :=
  raw_levels.foldN (lit 0) (ifLE
    ((hr.lift ℕ).ensembleSame (index ℕ) (hx.lift ℕ) (hy.lift ℕ)) (lit 0) (index ℕ) (acc ℕ))

/-- Read the signed entry only in the selected cell. -/
theorem ensembleContribution (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) (hy : Clean s y) :
    Clean s (ArrayEnsembleTests.contribution r b h x i y) :=
  ifLE (lit 1) (hr.ensembleSame hh hy hx) (hb.row siteCount hi hy) (lit 0).cast

/-- Sum the contributions over site indices. -/
theorem ensembleTotal (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) : Clean s (ArrayEnsembleTests.total r b h x i) :=
  siteCount.sum (hr.outer.ensembleContribution hb.outer hh.outer hx.outer hi.outer idx)

/-- Conjunction with a constant false branch. -/
theorem ensembleBoth (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayEnsembleScans.both x y) :=
  ifLE hx (lit 0) (lit 0) hy

/-- Disjunction with the first successful operand as result. -/
theorem ensembleEither (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayEnsembleScans.either x y) :=
  ifLE hx (lit 0) hy hx

/-- Compare the totals of two rows in the same cell. -/
theorem ensembleStrict (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayEnsembleScans.strict r b h x i j) :=
  ifLE (hr.ensembleTotal hb hh hx hj) (hr.ensembleTotal hb hh hx hi) (lit 0) (lit 1)

/-- Test the pair of discrepancies before the initial repair. -/
theorem ensembleStartTest (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hy : Clean s y) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayEnsembleScans.startTest r b h x y i j) :=
  (hr.ensembleStrict hb hh hx hj hi).ensembleBoth (hr.ensembleStrict hb hh hy hj hi)

/-- The height scan tests the site bound by the enclosing search. -/
theorem ensembleLeaf (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayEnsembleScans.leaf r b h x i j) :=
  siteCount.first hx ((hr.outer.ensembleSame hh.outer idx hx.outer).ensembleBoth
    (hh.outer.succ.all (hr.outer.outer.ensembleStrict hb.outer.outer idx idx.outer
      hj.outer.outer hi.outer.outer)))

/-- Search the parent for a discrepancy in the opposite direction. -/
theorem ensembleRepairSite (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayEnsembleScans.repairSite r b h x i j) :=
  siteCount.first hx ((hr.outer.ensembleSame hh.outer.succ idx hx.outer).ensembleBoth
    (hr.outer.ensembleStrict hb.outer hh.outer idx hi.outer hj.outer))

/-- Reverse the row comparison for a minimum. -/
theorem ensembleImproves (high : Bool) (hr : Clean s r) (hb : Clean s b) (hh : Clean s h)
    (hx : Clean s x) (hi : Clean s i) (hj : Clean s j) :
    Clean s (ArrayEnsembleScans.improves high r b h x i j) := by
  cases high
  · exact hr.ensembleStrict hb hh hx hj hi
  · exact hr.ensembleStrict hb hh hx hi hj

/-- Check for the absence of a strict improvement. -/
theorem ensembleExtreme (high : Bool) (hr : Clean s r) (hb : Clean s b) (hn : Clean s n)
    (hh : Clean s h) (hx : Clean s x) (hi : Clean s i) :
    Clean s (ArrayEnsembleScans.extreme high r b n h x i) :=
  hn.all ((ensembleImproves high hr.outer hb.outer hh.outer hx.outer hi.outer idx).indicator
    (lit 0))

/-- Search for a strict improvement with the current row as fallback. -/
theorem ensembleBetter (high : Bool) (hr : Clean s r) (hb : Clean s b) (hn : Clean s n)
    (hh : Clean s h) (hx : Clean s x) (hi : Clean s i) :
    Clean s (ArrayEnsembleScans.better high r b n h x i) :=
  hn.first hi (ensembleImproves high hr.outer hb.outer hh.outer hx.outer hi.outer idx)

/-- Search for an extremal row with zero as fallback. -/
theorem ensembleInitial (high : Bool) (hr : Clean s r) (hb : Clean s b) (hn : Clean s n)
    (hh : Clean s h) (hx : Clean s x) :
    Clean s (ArrayEnsembleScans.initial high r b n h x) :=
  hn.first (lit 0) (ensembleExtreme high hr.outer hb.outer hn.outer hh.outer hx.outer idx)

/-- Both extremality tests refer to the same candidate row. -/
theorem ensembleCrossing (hr : Clean s r) (hb : Clean s b) (hn : Clean s n)
    (hh : Clean s h) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayEnsembleScans.crossing r b n h x y) :=
  hn.first (lit 0)
    ((ensembleExtreme true hr.outer hb.outer hn.outer hh.outer hx.outer idx).ensembleBoth
      (ensembleExtreme false hr.outer hb.outer hn.outer hh.outer hy.outer idx))

/-- The repair count coincides with the insertion count. -/
theorem ensembleRows : Clean s ArrayEnsembleRepair.rows := insertRowCount

/-- Find the second cell using the two row registers. -/
theorem ensembleSibling (hs : 16 < s) : Clean s ArrayEnsembleRepair.sibling :=
  ensembleRepairSite (rowReg (by omega)) (rowReg (by omega)) (rowReg (by omega))
    (rowReg (by omega)) (rowReg (by omega)) (rowReg hs)

/-- Find the first source leaf. -/
theorem ensembleLeft (hs : 16 < s) : Clean s ArrayEnsembleRepair.left :=
  ensembleLeaf (rowReg (by omega)) (rowReg (by omega)) (rowReg (by omega))
    (rowReg (by omega)) (rowReg (by omega)) (rowReg hs)

/-- Reverse the row order and read the saved sibling. -/
theorem ensembleRight (hs : 17 < s) : Clean s ArrayEnsembleRepair.right :=
  ensembleLeaf (rowReg (by omega)) (rowReg (by omega)) (rowReg (by omega))
    (rowReg hs) (rowReg (by omega)) (rowReg (by omega))

/-- Check the crossing row in the current cell. -/
theorem ensembleTest (high : Bool) (hs : 14 < s) : Clean s (ArrayEnsembleRepair.test high) :=
  ensembleExtreme high (rowReg (by omega)) (rowReg (by omega)) ensembleRows
    (rowReg (by omega)) (rowReg hs) (rowReg (by omega))

/-- Select a row to exchange with the crossing row. -/
theorem ensembleChoice (high : Bool) (hs : 14 < s) :
    Clean s (ArrayEnsembleRepair.choice high) :=
  ensembleBetter high (rowReg (by omega)) (rowReg (by omega)) ensembleRows
    (rowReg (by omega)) (rowReg hs) (rowReg (by omega))

end Clean

namespace CleanCmd

open Clean

/-- Save the sibling and both leaves before either move. -/
theorem ensembleRepair : CleanCmd ArrayEnsembleRepair.repair :=
  seq (assign (ensembleSibling (by decide)) 17) (seq (assign (ensembleLeft (by decide)) 18)
    (seq (assign (ensembleRight (by decide)) 19)
      (seq (frameMove (by decide) (by decide) (by decide))
        (frameMove (by decide) (by decide) (by decide)))))

/-- Put the larger row first in either orientation. -/
theorem ensembleExchange (high : Bool) : CleanCmd (ArrayEnsembleRepair.exchange high) := by
  cases high
  · exact seq (assign (rowReg (by decide)) 15)
      (seq (assign (ensembleChoice false (by decide)) 16) ensembleRepair)
  · exact seq (assign (ensembleChoice true (by decide)) 15)
      (seq (assign (rowReg (by decide)) 16) ensembleRepair)

/-- Initialize the comparison register. -/
theorem ensembleZeroOperand : CleanCmd ArrayEnsembleRepair.zero :=
  assign (lit 0) 21

/-- Both outcomes of the extremality test have clean commands. -/
theorem ensemblePrepare (high : Bool) : CleanCmd (ArrayEnsembleRepair.prepare high) :=
  seq (assign (ensembleTest high (by decide)) 20) (seq ensembleZeroOperand
    (branch (ensembleExchange high) ensembleZeroOperand))

end CleanCmd
end OnlineMetricMatching.PathAllocation.LocalArrays
