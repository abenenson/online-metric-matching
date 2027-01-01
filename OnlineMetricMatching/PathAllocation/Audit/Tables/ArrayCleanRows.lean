module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Passes.ArrayCleanCommands
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSitesSearch
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleFrame
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleInsert

/-!
# Clean ensemble rows and tokens

`Clean.row` and `Clean.token` work inside indexed scans. The move searches
for a token at the original scratch frontier, then raises the frontier by one
to use the search result as a named slot. `CleanCmd.frameMove` specializes
this rule to the frame initialized by `frameSetup`. The initial clearing and
arrival commands are covered by `ensembleZero` and `ensembleInsert`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {s : ℕ} {q : ArrayRows.Args}

namespace Clean

variable {Γ : Scope} [ScopeHeight Γ] {base count i x y : Expr Γ ℕ}

/-- Start of the pair of natural counters for a row and site. -/
theorem rowAddress (hb : Clean s base) (hc : Clean s count) (hi : Clean s i)
    (hx : Clean s x) : Clean s (ArrayRows.address base count i x) := by
  have p := (hi.mul hc).add hx
  exact hb.add (p.add p)

/-- Read the signed row entry as the difference of the two counters. -/
theorem row (hb : Clean s base) (hc : Clean s count) (hi : Clean s i)
    (hx : Clean s x) : Clean s (ArrayRows.row base count i x) := by
  have a := hb.rowAddress hc hi hx
  exact (table ℕ a).cast.subR (table ℕ a.succ).cast

/-- Read a token at a computed index. -/
theorem token (hb : Clean s base) (hi : Clean s i) : Clean s (ArrayRows.token base i) :=
  table ℕ (hb.add hi)

/-- Branch on equality of natural expressions. -/
theorem rowIfEq {yes no : Expr Γ ℕ} (hx : Clean s x) (hy : Clean s y)
    (ht : Clean s yes) (hf : Clean s no) : Clean s (ArrayRows.ifEq x y yes no) :=
  ifLE hx hy (ifLE hy hx ht hf) hf

/-- Test the current token against the source site. -/
theorem rowTest (hb : Clean s base) (hx : Clean s x) : Clean s (ArrayRows.test base x) :=
  (hb.outer.token idx).rowIfEq hx.outer (lit 1) (lit 0)

/-- Search for the first token, allowing the end marker. -/
theorem rowLookup (hb : Clean s base) (hc : Clean s count) (hx : Clean s x) :
    Clean s (ArrayRows.lookup base count x) :=
  hc.sentinel (hb.rowTest hx)

/-- A register used by the row commands lies below scratch. -/
theorem rowReg {j : ℕ} (hj : j < s) : Clean s (ArrayRows.reg j) := scalar hj

/-- Search only in the selected row. -/
theorem rowLocate (hsel : q.selected < s) (hi : q.i < s) (ht : q.tb < s)
    (hl : q.len < s) (hx : q.src < s) : Clean s (ArrayRows.locate q) :=
  (rowReg hsel).rowIfEq (rowReg hi) ((rowReg ht).rowLookup (rowReg hl) (rowReg hx))
    (rowReg hl)

/-- The result of the search occupies the slot just below the new frontier. -/
theorem rowHitAddr (ht : q.tb < s + 1) : Clean (s + 1) (ArrayRows.hitAddr s q) :=
  (rowReg ht).add (rowReg (Nat.lt_succ_self s))

variable {b c j z : ArrayRows.NatExpr}

/-- Choose the counter for either sign. -/
theorem rowTarget (plus : Bool) (hb : Clean s b) (hc : Clean s c) (hj : Clean s j)
    (hz : Clean s z) : Clean s (ArrayRows.target plus b c j z) := by
  have a := hb.rowAddress hc hj hz
  cases plus
  · exact a.succ
  · exact a

/-- Increment the value read at the target address. -/
theorem rowInc (hz : Clean s z) : Clean s (ArrayRows.inc z) :=
  (table ℕ hz).succ

/-- Number of tokens including the arrival. -/
theorem frameLength (h : 0 < s) : Clean s ArrayEnsembleFrame.lengthE :=
  (rowReg h).succ

/-- Number of rows in the insertion loop. -/
theorem insertRowCount : Clean s ArrayEnsembleInsert.rowCount :=
  (k.pow 24).mul (k.pow 8)

/-- Use the request at the head and the staged predecessor elsewhere. -/
theorem insertShifted (h : 8 < s) : Clean s ArrayEnsembleInsert.shifted :=
  ifLE (rowReg h) (lit 0) (rowReg (lt_trans (by decide : 3 < 8) h))
    (lookup ℕ 15 (rowReg h).pred)

end Clean

namespace CleanCmd

open Clean

/-- Increment either counter of a row entry. -/
theorem rowAdd {b c i x : ArrayRows.NatExpr} (plus : Bool) (hb : Clean s b)
    (hc : Clean s c) (hi : Clean s i) (hx : Clean s x) :
    CleanCmd (ArrayRows.add s plus b c i x) := by
  have a := rowTarget plus hb hc hi hx
  exact store a.rowInc a

/-- Store the destination at the search result. -/
theorem rowHitStore (ht : q.tb < s + 1) (hy : q.dst < s + 1) :
    CleanCmd (ArrayRows.hitStore s q) :=
  store (rowReg hy) (rowHitAddr ht)

/-- A miss resets the scratch slot instead of writing a token. -/
theorem rowReplaceIfHit (ht : q.tb < s + 1) (hy : q.dst < s + 1) :
    CleanCmd (ArrayRows.replaceIfHit s q) :=
  branch setN (rowHitStore ht hy)

/-- Only the destination is first read after raising the scratch frontier. -/
theorem rowUpdateToken (hsel : q.selected < s) (hi : q.i < s) (ht : q.tb < s)
    (hl : q.len < s) (hx : q.src < s) (hy : q.dst < s + 1) :
    CleanCmd (ArrayRows.updateToken s q) :=
  seq (code (rowLocate hsel hi ht hl hx)) (rowReplaceIfHit (Nat.lt_succ_of_lt ht) hy)

/-- All eight registers are read at the original frontier during a full move. -/
theorem rowMove (hb : q.rb < s) (ht : q.tb < s) (hc : q.count < s) (hi : q.i < s)
    (hx : q.src < s) (hy : q.dst < s) (hsel : q.selected < s) (hl : q.len < s) :
    CleanCmd (ArrayRows.move s q) :=
  seq (rowAdd true (rowReg hb) (rowReg hc) (rowReg hi) (rowReg hy))
    (seq (rowAdd false (rowReg hb) (rowReg hc) (rowReg hi) (rowReg hx))
      (rowUpdateToken hsel hi ht hl hx (Nat.lt_succ_of_lt hy)))

/-- In the ensemble frame only the row, source and destination slots vary. -/
theorem frameMove {i src dst : ℕ} (hi : i < 24) (hx : src < 24) (hy : dst < 24) :
    CleanCmd (ArrayEnsembleFrame.move i src dst) :=
  rowMove (q := ⟨4, 5, 6, i, src, dst, 2, 7⟩)
    (by decide : 4 < 24) (by decide : 5 < 24) (by decide : 6 < 24)
    hi hx hy (by decide : 2 < 24) (by decide : 7 < 24)

/-- Assign the two bases, site count and new length. -/
theorem frameSetup : CleanCmd ArrayEnsembleFrame.setup :=
  seq (assign (baseE 7) 4) (seq (assign (baseE 8) 5)
    (seq (assign siteCount 6) (assign (frameLength (by decide)) 7)))

/-- Fill a slice with counter slot eight. -/
theorem ensembleFill (i : ℕ) {count val : ArrayRows.NatExpr} (hc : Clean 24 count)
    (hv : Clean 24 val) : CleanCmd (ArrayEnsembleInsert.fill i count val) :=
  fill (baseE i) hc hv (by decide)

/-- Clear both banks of row counters. -/
theorem ensembleZero : CleanCmd ArrayEnsembleInsert.zero :=
  ensembleFill 7 ((k.add (lit 1)).pow 100) (lit 0)

/-- Increment one row at the arriving site. -/
theorem ensemblePlus : CleanCmd ArrayEnsembleInsert.plus :=
  rowAdd true (rowReg (by decide)) (rowReg (by decide)) (rowReg (by decide))
    (rowReg (by decide))

/-- Visit every row. -/
theorem ensembleIncrement : CleanCmd ArrayEnsembleInsert.increment :=
  traverse insertRowCount 8 ensemblePlus

/-- Save the previous token vector. -/
theorem ensembleStage : CleanCmd ArrayEnsembleInsert.stage :=
  ensembleFill 15 (rowReg (by decide)) (lookup ℕ 8 (rowReg (by decide)))

/-- Prepend the incoming token to the saved vector. -/
theorem ensemblePrepend : CleanCmd ArrayEnsembleInsert.prepend :=
  ensembleFill 8 (rowReg (by decide)) (insertShifted (by decide))

/-- The complete arrival update uses only fixed registers and clean table operations. -/
theorem ensembleInsert : CleanCmd ArrayEnsembleInsert.insert :=
  seq ensembleIncrement (seq ensembleStage ensemblePrepend)

end CleanCmd
end OnlineMetricMatching.PathAllocation.LocalArrays
