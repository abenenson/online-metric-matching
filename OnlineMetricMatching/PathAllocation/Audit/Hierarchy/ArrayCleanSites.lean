module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayLayout

/-!
# Clean site scans and table reads

The tests in a representative scan see the current copy index. Composing
their certificates gives `siteCount`, `repCopy` and `siteIndex`, then the
three rounded distance reads. The same `lookup2D` rule works in either bank.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {x y z : Expr Γ ℕ}

/-- Read the distance between two copies. -/
theorem copyMetric (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArraySites.copyMetric x y) :=
  ((hx.mul m).add hy).metric

/-- Test whether two copies occupy the same site. -/
theorem same (hx : Clean s x) (hy : Clean s y) : Clean s (ArraySites.same x y) :=
  (hx.copyMetric hy).indicator (lit 0).cast

/-- Count earlier copies at this site to test for a representative. -/
theorem isRep (hx : Clean s x) : Clean s (ArraySites.isRep x) :=
  (hx.sumN (hx.outer.same idx)).indicator (lit 0)

/-- Count representatives in a prefix. -/
theorem countBefore (hx : Clean s x) : Clean s (ArraySites.countBefore x) :=
  hx.sumN idx.isRep

/-- Count all sites from the copy count. -/
theorem siteCount : Clean s (ArraySites.siteCount (Γ := Γ)) :=
  m.countBefore

variable {test : Expr Γ.indexed ℕ}

/-- Mask the index by the representative test and the supplied predicate. -/
theorem contribution (ht : Clean s test) : Clean s (ArraySites.contribution test) :=
  ifLE (lit 1) idx.isRep (ifLE (lit 1) ht idx (lit 0)) (lit 0)

/-- The code bound does not require uniqueness of a successful test. -/
theorem pick (ht : Clean s test) : Clean s (ArraySites.pick test) :=
  m.sumN ht.contribution

/-- Compare the current rank with a site index in the outer scope. -/
theorem atRank (hx : Clean s x) : Clean s (ArraySites.atRank x) :=
  ifLE idx.countBefore hx.outer (hx.outer.indicator idx.countBefore) (lit 0)

/-- Find the representative copy by rank. -/
theorem repCopy (hx : Clean s x) : Clean s (ArraySites.repCopy x) :=
  hx.atRank.pick

/-- Recover a site index from a copy. -/
theorem siteIndex (hx : Clean s x) : Clean s (ArraySites.siteIndex x) :=
  (idx.same hx.outer).pick.countBefore

/-- Read a distance through the two representative copies. -/
theorem siteMetric (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArraySites.siteMetric x y) :=
  hx.repCopy.copyMetric hy.repCopy

/-- Round up by the bounded ceiling scan. -/
theorem roundUp {d : Expr Γ ℝ} (hd : Clean s d) : Clean s (ArrayMetric.roundUp d) :=
  hd.ceilUpTo (k.mul k)

/-- Rounded site distance. -/
theorem sites (hx : Clean s x) (hy : Clean s y) : Clean s (ArrayMetric.sites x y) :=
  (hx.siteMetric hy).roundUp

/-- Rounded distance from a request to a copy. -/
theorem requestCopy (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayMetric.requestCopy x y) :=
  (hx.request.copyMetric hy).roundUp

/-- Rounded distance between requests. -/
theorem requests (hx : Clean s x) (hy : Clean s y) : Clean s (ArrayMetric.requests x y) :=
  (hx.request.copyMetric hy.request).roundUp

/-- Slice starts use only the size register and literals. -/
theorem baseE (i : ℕ) : Clean s (ArrayLayout.baseE (Γ := Γ) i) :=
  ((lit 8).add k).add ((lit i).mul ((k.add (lit 1)).pow 100))

/-- Add a dynamic offset to a static slice's start. -/
theorem offset (i : ℕ) (hx : Clean s x) : Clean s (ArrayLayout.offset i x) :=
  (baseE i).add hx

/-- Flatten a row and column with a computed stride. -/
theorem rowMajor (hx : Clean s x) (hy : Clean s y) (hz : Clean s z) :
    Clean s (ArrayLayout.rowMajor x y z) :=
  (hx.mul hy).add hz

variable (α : Type) [Bank α] [ValueHeight α] [DirectCopy α] [ChecksIndirect α]

/-- Read a single entry in either bank. -/
theorem lookup (i : ℕ) (hx : Clean s x) : Clean s (ArrayLayout.lookup α i x) :=
  table α (offset i hx)

/-- Read a row-major table in either bank. -/
theorem lookup2D (i : ℕ) (hx : Clean s x) (hy : Clean s y) (hz : Clean s z) :
    Clean s (ArrayLayout.lookup2D α i x y z) :=
  lookup α i (hx.rowMajor hy hz)

variable {base : Expr Scope.empty ℕ} {i : ℕ}

/-- The slice cursor is a named scalar below the scratch frontier. -/
theorem exprOffset (hb : Clean s base) (hi : i < s) : Clean s (base.offset i) :=
  hb.add (scalar hi)

/-- Read the source of a slice copy at the current cursor. -/
theorem source (hb : Clean s base) (hi : i < s) : Clean s (Expr.source α base i) :=
  table α (hb.exprOffset hi)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
