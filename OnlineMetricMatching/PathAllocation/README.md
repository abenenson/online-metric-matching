# Path allocation

The public imports form three layers. Follow [Cost.lean](Cost.lean)
for competitive analysis, [PolynomialTime.lean](PolynomialTime.lean)
for the exact real RAM and [Time.lean](Time.lean) for the joint result.
The [paper map](../../docs/paper-map.md) runs in the opposite direction,
from the argument to the source.

The files in this directory are entry points. The subdirectories group
the supporting proofs by task. Moving between them changes the import
path but keeps the declaration namespace `OnlineMetricMatching.PathAllocation`.
For example, `OnlineMetricMatching.PathAllocation.Coverage.Coverage` defines
`Offers.coverage`. Importing `OnlineMetricMatching.PathAllocation.Cost`
also makes that lemma available.

## Trace a request through the cost proof

[Statement](Statement.lean) fixes the ratio and quantifiers.
[Cost](Cost.lean) connects [the explicit service rule](Service/ConcreteEngine.lean)
to [the reduction](Transfer/EngineSupply.lean). To see why a choice is affordable,
work backwards through these steps.

1. [`SamplePrimitive`](Service/SamplePrimitive.lean) converts a comparison on each sampled tree into
   expected integral cost. [`SampleTrajectory`](Service/SampleTrajectory.lean) gets the comparison by
   adding the bounds for individual service steps. [`TransportTrace`](Service/Transport/TransportTrace.lean)
   accounts for changes to the physical inventory.
2. [`SampleEngineStep`](Service/SampleEngineStep.lean) proves the required one-step condition.
   [`GameTicks`](Service/GameTicks.lean) moves from the mixture to integer quantities.
   [`ProbabilityUpdates`](Solver/Updates/ProbabilityUpdates.lean) bounds the mixture of replies, using
   [`SmoothOracle`](Solver/Updates/SmoothOracle.lean) to evaluate each update to sufficient precision.
3. [`GameWitness`](Solver/GameWitness.lean) supplies a good pure reply for each test point.
   [`ProductRepair`](Service/Feasibility/ProductRepair.lean) controls the error from violating the local
   constraints. [`EnvelopeReply`](Service/EnvelopeReply.lean) pulls the comparison back to the
   prefix before the request.
4. [`SampleDeletion`](Charge/Sampling/SampleDeletion.lean) removes the newest row. This is where
   [`SampleContest`](Charge/Sampling/SampleContest.lean) and [`ChargeModulus`](Charge/ChargeModulus.lean) meet the feasible route
   comparison in [`SampleLift`](Lift/SampleLift.lean). [`RowCharge`](Charge/RowCharge.lean) gives the underlying
   deterministic inequality.
5. For the cost of describing a route's endpoint, read [`Code`](Routes/Code.lean)
   and [`RouteCode`](Routes/RouteCode.lean). [`Hierarchy`](Hierarchy/Hierarchy.lean) and
   [`OfferBudget`](Coverage/OfferBudget.lean) supply the estimates over the random partitions.

The comparison may use different assignments of past requests.
[`Ensemble`](Rounding/Ensemble.lean) and [`MarkedEnsemble`](Rounding/MarkedEnsemble.lean) give the irrevocable integral rule.
[`OnlineMarker`](Marks/OnlineMarker.lean) and [`TwoPass`](Transfer/TwoPass.lean) combine two runs. The offline matching
in [`OfflineRearrange`](OfflineRearrange.lean) appears only in the analysis.

## Where the coverage allowance enters

All three steps below can be read with the cost import alone.

1. [`Network.extract`](Coverage/HalfArc.lean) finds a trail to a first exit.
   [`Offers.deterministic` and `Offers.coverage`](Coverage/Coverage.lean)
   pack the trails and average over two assignments.
   [`CellData.coverage`](Coverage/CoverageOffers.lean) checks the payments
   for one cell's menu and law.
2. Each vertex may have a different assignment law.
   [`SeparateLaws.local_coverage` and `SeparateLaws.perturbed`](Laws/SeparateLawsCoverage.lean)
   compare the resulting capacities with the common ones.
   [`SeparateLaws.Perturbed.trimmed`](Laws/SeparateLawsCoverage.lean) removes
   excess mass at a loss of at most twice the allowance.
   [`SeparateLaws.Perturbed.half`](Laws/SeparateLawsCoverage.lean) gives every
   maximizing plan at least half the variation minus one allowance.
3. [`SeparateLaws.Perturbed.lift` and `largest`](Lift/SeparateLawsLift.lean)
   carry that loss through price extension.
   [`SampleLift.perturbed`](Lift/SampleLiftCoverage.lean) supplies the sampled
   hypotheses. [`SampleLift.largest`](Lift/SampleLift.lean) applies the extension
   in [`SampleDeletion.from_feasible` and `reply`](Charge/Sampling/SampleDeletion.lean).

For comparison, the [umbrella](../../OnlineMetricMatching.lean) also exports
[`Core`](Core.lean). Under exact marginals,
[`CellData.coverage_law`](Coverage/CoverageLaw.lean) supplies the witness for
[`CellData.routed_half`](Coverage/PaidRoutes.lean). This comparison lies
outside the import chains for cost and execution.

## Follow the executed command

[ArrayTime](ArrayTime.lean) assembles the program. Its `pass` processes
a prefix in chronological order, its `cmd` runs the two passes around
the marker, and its `program` includes the outer driver.

For the reduction from a component command to both bounds, start with
[`TapePolicy`](Execution/Policy/TapePolicy.lean) and its
[`NormalizedPolicy`](Execution/Policy/NormalizedPolicy.lean) contract.
[`ArrayCleanPolicy`](Execution/Policy/ArrayCleanPolicy.lean) defines the
command that clears the workspace. For the checks on the size switch
and final labels, see [`ArrayCleanCommandsPolicy`](Audit/Passes/ArrayCleanCommandsPolicy.lean).

| Operation | Definitions and correctness |
| --- | --- |
| Read metric data and random words | [`ArrayMetric`](Execution/Hierarchy/ArrayMetric.lean), [`ArrayDraw`](Execution/Hierarchy/ArrayDraw.lean), [`ArrayRaw`](Execution/Hierarchy/ArrayRaw.lean) |
| Lay out the current game | [`GameSlots`](Execution/Slots/GameSlots.lean), [`ArrayEntries`](Execution/Slots/ArrayEntries.lean), [`ArrayGameInput`](Execution/Game/ArrayGameInput.lean) |
| Evaluate a term of the payoff | [`GameExpansion`](Solver/GameExpansion.lean), [`ArrayPacket`](Execution/Packets/ArrayPacket.lean), [`ArrayGradient`](Execution/Solver/ArrayGradient.lean) |
| Run updates and count replies | [`ArraySolverProgramCode`](Execution/Solver/ArraySolverProgramCode.lean), [`ArraySolverProgram`](Execution/Solver/ArraySolverProgram.lean), [`ArrayVisitCounts`](Execution/Solver/ArrayVisitCounts.lean) |
| Pool stock and accumulate service | [`ArrayPoolProgram`](Execution/Passes/ArrayPoolProgram.lean), [`ArrayBatch`](Execution/Passes/ArrayBatch.lean) |
| Update the selected integral row and recover a label | [`ArrayEnsembleTicks`](Execution/Ensemble/ArrayEnsembleTicks.lean), [`ArraySelected`](Execution/Labels/ArraySelected.lean), [`ArrayLabelProgram`](Execution/Labels/ArrayLabelProgram.lean) |
| Repeat in arrival order | [`ArrayRowCycleStep`](Execution/Passes/ArrayRowCycleStep.lean), [`ArrayChronologyPass`](Execution/Passes/ArrayChronologyPass.lean), [`ArrayMarkProgram`](Execution/Marks/ArrayMarkProgram.lean) |
| Compile and clear the work space | [`LocalArraysCompiler`](Execution/Language/LocalArraysCompiler.lean), [`LocalClear`](Execution/Language/LocalClear.lean), [`ArrayPolicy`](Execution/Policy/ArrayPolicy.lean) |

## Audit one rational operation

The `Audit` subtree proves height and write properties of the same
expressions used in `Execution`. For example, [`ArrayPacket`](Execution/Packets/ArrayPacket.lean)
reads an atom. Start with [`ArrayCleanPacket`](Audit/Game/ArrayCleanPacket.lean) to see
which properties the driver needs. Follow [`ArrayCleanGradient`](Audit/Game/ArrayCleanGradient.lean) and
[`ArrayCleanExpr`](Audit/Expressions/ArrayCleanExpr.lean) for an update, or [`ArrayMarkHeights`](Audit/Passes/ArrayMarkHeights.lean) for a mark.
[`BitDriverAudit`](Audit/Driver/BitDriverAudit.lean) turns these local facts into bounds on a history.

Read [`BitTime`](BitTime.lean) with [`RationalBound`](RationalBound.lean) for the final statement.
[`RationalProgram`](Replay/RationalProgram.lean) proves agreement of the output labels and states.
[`BitPricedHistory`](Replay/BitPricedHistory.lean) connects the price of a single tick in [`BitPricing`](Replay/BitPricing.lean)
to the price of an entire history. See the [verification guide](../../docs/verification.md)
for the input assumptions and limits of that price model.
