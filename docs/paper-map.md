# From the paper to Lean

For the theorem and lemma statements, see the [verification table](verification.md)
and [PaperResults.lean](../OnlineMetricMatching/PaperResults.lean).
For the proofs behind those statements, use the module list below. The section
and equation numbers follow the [paper](../paper/online-metric-matching.pdf).
Names in the last column are local to the linked files.

## Modules in reading order

| Paper | Module | Where to start |
| --- | --- | --- |
| §1, Theorem 1 | [EveryMetric](../OnlineMetricMatching/EveryMetric.lean) | `polynomialMatchingBound` extends both guarantees to every metric space by restricting the metric to the sites and requests in each run. |
| §1, expected cost | [EveryMetric](../OnlineMetricMatching/EveryMetric.lean) | `matchingBound` gives one finite lottery per placement with log-log exponent 11. |
| §§2–3, online rule | [Model](../OnlineMetricMatching/Model.lean) | `Rule`, `Algorithm` and `Competitive` specify the information available at each arrival. |
| §3, recommendations | [PrivateService](../OnlineMetricMatching/Redirection/PrivateService.lean) | `targets` reads the guides and `transform` produces the history seen by the tree. |
| §4, Lemma 2 | [ReplayCost](../OnlineMetricMatching/DistanceReduction/ReplayCost.lean) and [Rescaling](../OnlineMetricMatching/DistanceReduction/Rescaling.lean) | `phase_reduction` gives the factor 12. `reduce_to_normalized` includes projection. |
| §4, Lemma 3, (1) | [WeightedDerivatives](../OnlineMetricMatching/Prices/WeightedDerivatives.lean) and [OrientedIntegration](../OnlineMetricMatching/Guides/OrientedIntegration.lean) | `upper_interval` is the one-dimensional estimate. `integrate` averages over the other coordinates. |
| §5, Lemmas 4–5, (2)–(3) | [SharedThreshold](../OnlineMetricMatching/GrowthAndCuts/SharedThreshold.lean), [GrowthVariation](../OnlineMetricMatching/GrowthAndCuts/GrowthVariation.lean) and [ProtectedPositions](../OnlineMetricMatching/GrowthAndCuts/ProtectedPositions.lean) | `T` and `protects` define variation and protection. See `variation` and `segment_length` for the bounds. |
| §6, Lemma 6, (4) | [ColorCoins](../OnlineMetricMatching/SplitCompetition/ColorCoins.lean), [GroupNets](../OnlineMetricMatching/SplitCompetition/GroupNets.lean) and [FirstSeparation](../OnlineMetricMatching/SplitCompetition/FirstSeparation.lean) | `F` is the minimum score. See `nets_exist` for the construction and `first_coin_ne` for distinct winners. |
| §7, Lemma 7, (5) | [Hierarchy](../OnlineMetricMatching/TreeRule/Hierarchy.lean) and [RecursiveCost](../OnlineMetricMatching/TreeRule/RecursiveCost.lean) | `weight` uses descendant counts. `tree_rule` bounds cost by the bill. |
| §7, Lemma 8, (6) | [PathWeight](../OnlineMetricMatching/BelowCut/PathWeight.lean) | `tree_path` uses the same weight. `pathLoss` is the paper's $A_q$. |
| §8, Lemma 9, (7)–(9) | [SegmentCharges](../OnlineMetricMatching/GuideCosts/SegmentCharges.lean) and [EndpointWeights](../OnlineMetricMatching/GuideCosts/EndpointWeights.lean) | `w`, `p`, `price` and `guideDist` define the auxiliary metric. `w_mean` averages over offsets. |
| §8, Lemmas 10–11, (10)–(11) | [StableSegments](../OnlineMetricMatching/GuideCosts/StableSegments.lean) and [ExpectedDistance](../OnlineMetricMatching/GuideCosts/ExpectedDistance.lean) | `growth_at_disagreement` controls a changed turn. `sum_guideDist_le` sums the distances for one edge. |
| §8, (12)–(13) | [PriceVariation](../OnlineMetricMatching/GuideCosts/PriceVariation.lean) and [SpatialSum](../OnlineMetricMatching/GuideCosts/SpatialSum.lean) | (12) is the per-split step inside `price_variation`. `Spatial.full` proves (13). |
| §9, Lemma 12, (14) | [NestedMatching](../OnlineMetricMatching/Guides/NestedMatching.lean) and [IncrementDerivative](../OnlineMetricMatching/Guides/IncrementDerivative.lean) | `guide_rule` gives nested sets. `progress_slope` differentiates the increment at a fixed report. |
| §9, Lemma 13, (15)–(17) | [SignedStop](../OnlineMetricMatching/GuideDerivatives/SignedStop.lean) and [JointRecommendations](../OnlineMetricMatching/GuideDerivatives/JointRecommendations.lean) | `step_bounds`, `split_bound` and `signed_stop` all use `step`, including its upper faces. |
| §10, Lemma 14, (18)–(19) | [PrivateService](../OnlineMetricMatching/Redirection/PrivateService.lean) | `play_bound` combines the two inequalities separated in `PaperResults`. |
| §10, (20)–(21) | [EndpointCharges](../OnlineMetricMatching/Redirection/EndpointCharges.lean) and [StopPayment](../OnlineMetricMatching/Redirection/StopPayment.lean) | `endpoint_charge_le` pays for either endpoint. See `lower` and `lower_nn` for the signed payment. |
| §10, conclusion | [ExpectedCost](../OnlineMetricMatching/Redirection/ExpectedCost.lean) and [DistanceTransfer](../OnlineMetricMatching/Redirection/DistanceTransfer.lean) | `from_guides` compares with a single offline matching. `explicit_ratio` transfers the estimate to arbitrary distances. |
| §11, running time | [RunningTime](../OnlineMetricMatching/RunningTime.lean) | Start with the interpreter and the uniform guarantee. |

## The program in Section 11

Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.

The [machine](../OnlineMetricMatching/RunningTime/Machine.lean) executes
one setup command and one response command. The proof connects these commands
to the mathematical rule, then bounds their total cost on every tape.

| Part of the running-time proof | Mathematics and specifications | Program and simulation |
| --- | --- | --- |
| Machine and time bound | [Guarantee](../OnlineMetricMatching/RunningTime/Guarantee.lean), [Bounds](../OnlineMetricMatching/RunningTime/Bounds.lean) | [Machine](../OnlineMetricMatching/RunningTime/Machine.lean), [Commands/](../OnlineMetricMatching/RunningTime/Commands/), [Example](../OnlineMetricMatching/RunningTime/Example.lean) |
| Optimal prefix matching | [AugmentingPaths](../OnlineMetricMatching/RunningTime/AugmentingPaths.lean), [Paths/](../OnlineMetricMatching/RunningTime/Paths/) | [PathCommands/](../OnlineMetricMatching/RunningTime/PathCommands/) |
| Projection, budget reset to twice the optimum and replay | [DoublingReplay](../OnlineMetricMatching/RunningTime/DoublingReplay.lean), [Replay/](../OnlineMetricMatching/RunningTime/Replay/) | [ReplayCommands/](../OnlineMetricMatching/RunningTime/ReplayCommands/) |
| Component search, local indexing and scaled distances | [Replay/ComponentPolicies](../OnlineMetricMatching/RunningTime/Replay/ComponentPolicies.lean) | [ReplayCommands/ComponentTables/](../OnlineMetricMatching/RunningTime/ReplayCommands/ComponentTables/) |
| Uniform draws and expected cost | [UniformCoins/](../OnlineMetricMatching/RunningTime/UniformCoins/), [Measurable](../OnlineMetricMatching/RunningTime/Measurable.lean) | [Commands/TapeCache](../OnlineMetricMatching/RunningTime/Commands/TapeCache.lean), [GuideCommands/DrawCoin](../OnlineMetricMatching/RunningTime/GuideCommands/DrawCoin.lean) |
| Growth, cuts, nets and winning centers | [SiteRanks](../OnlineMetricMatching/RunningTime/SiteRanks.lean), [Geometry/Palette](../OnlineMetricMatching/RunningTime/Geometry/Palette.lean) | [GeometryScales](../OnlineMetricMatching/RunningTime/GeometryScales.lean), [Geometry/](../OnlineMetricMatching/RunningTime/Geometry/), [GeometryCommands](../OnlineMetricMatching/RunningTime/GeometryCommands.lean), [GuideCommands/WinnerTables](../OnlineMetricMatching/RunningTime/GuideCommands/WinnerTables.lean) |
| Exact guide distances and prices | [GuideDistance/](../OnlineMetricMatching/RunningTime/GuideDistance/), [GuideDistance](../OnlineMetricMatching/RunningTime/GuideDistance.lean) | [GuideCommands/](../OnlineMetricMatching/RunningTime/GuideCommands/), [GuideTables/](../OnlineMetricMatching/RunningTime/GuideTables/), [GuideMatrix/](../OnlineMetricMatching/RunningTime/GuideMatrix/) |
| Guide recommendations | [Paths/PrefixGuide](../OnlineMetricMatching/RunningTime/Paths/PrefixGuide.lean) | [GuideLoop/](../OnlineMetricMatching/RunningTime/GuideLoop/), [Policy/AllGuides](../OnlineMetricMatching/RunningTime/Policy/AllGuides.lean) |
| Redirection and private tree service | [UniformCoins/RankedService](../OnlineMetricMatching/RunningTime/UniformCoins/RankedService.lean), [TreeCommands/Recorded](../OnlineMetricMatching/RunningTime/TreeCommands/Recorded.lean) | [Redirection/](../OnlineMetricMatching/RunningTime/Redirection/), [TreeCommands/](../OnlineMetricMatching/RunningTime/TreeCommands/) |
| One program for all instances | [Assembly/](../OnlineMetricMatching/RunningTime/Assembly/), [Policy/Rule](../OnlineMetricMatching/RunningTime/Policy/Rule.lean) | [Policy/Component](../OnlineMetricMatching/RunningTime/Policy/Component.lean), [PolynomialTime](../OnlineMetricMatching/RunningTime/PolynomialTime.lean) |

## Notation and choices

* The paper's K and Λ are `Scales.K` and `Scales.ell`. The rounded parameter K̂
  is `SegmentGuides.K`. A turn is a `segment` and its number is `ordinal`.
* The paper's node cost W includes the radius. In (5) and (6) look for
  `2 ^ j * H.weight j u` with `H : Tree.Hierarchy X`. The rate is one plus
  the natural logarithm of the descendant count.
* At a reset, the [program](../OnlineMetricMatching/RunningTime/PolynomialTime.lean)
  sets the budget to twice the new prefix optimum. The separate
  [finite lottery proof](../OnlineMetricMatching/DistanceReduction/DyadicPhases.lean)
  rounds up to a power of two. Both budgets cover the optimum, never exceed
  twice the optimum and at least double between positive phases.
* The finite lottery proof includes draws for unused colors. They affect no scores.
  [UniformThreshold](../OnlineMetricMatching/GrowthAndCuts/UniformThreshold.lean)
  and [CommonLottery](../OnlineMetricMatching/GuideDerivatives/CommonLottery.lean)
  represent the outcomes needed for all histories by finite lotteries.
