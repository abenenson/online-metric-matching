module

public import OnlineMetricMatching.MatchingBound
public import OnlineMetricMatching.RunningTime
public import OnlineMetricMatching.PaperResults
public import OnlineMetricMatching.EveryMetric
public import OnlineMetricMatching.PathAllocation.OfflineBlocks
public import OnlineMetricMatching.PathAllocation.OfflineRearrange
public import OnlineMetricMatching.PathAllocation.Time
public import OnlineMetricMatching.PathAllocation.Core

/-!
# Online metric matching

For the current theorem, start at `OnlineMetricMatching.PathAllocation.Statement`.
It uses the same `Algorithm`, `Competitive` and `RunningTime.Solves` as the
earlier proof. The argument works on arbitrary metric spaces.

* Import `OnlineMetricMatching.PathAllocation.Cost` alone for
  `PathAllocation.matchingBoundExplicit`. One lottery per placement works
  on all fixed request sequences of length at most the number of copies.
* `PathAllocation.polynomialMatchingBoundExplicit` gives both tape models for
  one program. `PathAllocation.rationalProgramBound` includes rational replay
  with a polynomial charge under the stated pricing rules.
* The offline comparison lemmas used to analyze marks are also available
  from this import. They do not supply information to the online program.

For the earlier exponent 4/3, see `OnlineMetricMatching.EveryMetric` and
`OnlineMetricMatching.PaperResults`. Their statements and imports are unchanged.
-/
