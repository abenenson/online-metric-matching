module

public import OnlineMetricMatching.RunningTime.PolynomialTime
public import OnlineMetricMatching.RunningTime.ModelChecks
public import OnlineMetricMatching.RunningTime.PathChecks
public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseChecks
public import OnlineMetricMatching.RunningTime.TreeCommands.Checks

/-!
# Polynomial-time online metric matching

Read `Machine.lean` and `Guarantee.lean` first, then `PolynomialTime.lean`
for the finite-space proof of `RunningTime.polynomialMatchingBound`.
In `OnlineMetricMatching/EveryMetric.lean`, `EveryMetric.polynomialMatchingBound`
then extends the same program to all metric spaces by restricting each run to
the copies and the requests it sees. Paths in the table below are relative
to `OnlineMetricMatching/RunningTime/`.

One fixed program on an exact real RAM prepares memory once and answers
each request before seeing the next. It sees only distances to server
copies, uses independent uniform real draws, and pays for memory and
control flow. The polynomial bounds all ticks on every tape, including
setup and all arrivals. The expected cost bound averages over the tape
for a fixed request sequence.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.

Follow the table from top to bottom to reconstruct the proof. The middle
column gives the mathematical specifications and estimates. The last
column points to their implementation in finite commands and the proofs
that the commands meet those specifications within their tick budgets.

| Part of the running-time proof | Mathematics and specifications | Program and simulation |
| --- | --- | --- |
| Machine and time bound | `Guarantee.lean`, `Bounds.lean` | `Machine.lean`, `Commands/`, `Example.lean` |
| Optimal prefix matching | `AugmentingPaths.lean`, `Paths/` | `PathCommands/` |
| Projection, budget reset to twice the optimum and replay | `DoublingReplay.lean`, `Replay/` | `ReplayCommands/` |
| Component search, local indexing and scaled distances | `Replay/ComponentPolicies.lean` | `ReplayCommands/ComponentTables/` |
| Uniform draws and expected cost | `UniformCoins/`, `Measurable.lean` | `Commands/TapeCache.lean`, `GuideCommands/DrawCoin.lean` |
| Growth, cuts, nets and winning centers | `SiteRanks.lean`, `Geometry/Palette.lean` | `GeometryScales.lean`, `Geometry/`, `GeometryCommands.lean`, `GuideCommands/WinnerTables.lean` |
| Exact guide distances and prices | `GuideDistance/`, `GuideDistance.lean` | `GuideCommands/`, `GuideTables/`, `GuideMatrix/` |
| Guide recommendations | `Paths/PrefixGuide.lean` | `GuideLoop/`, `Policy/AllGuides.lean` |
| Redirection and private tree service | `UniformCoins/RankedService.lean`, `TreeCommands/Recorded.lean` | `Redirection/`, `TreeCommands/` |
| One program for all instances | `Assembly/`, `Policy/Rule.lean` | `Policy/Component.lean`, `PolynomialTime.lean` |

For the last step, `Assembly/TimeAndCost.lean` combines a component policy
and a replay procedure. `PolynomialTime.lean` supplies both implementations.
The command proofs handle ties and both endpoints of the uniform draws on
every tape. Almost-everywhere agreement enters only in the cost comparison.
-/
