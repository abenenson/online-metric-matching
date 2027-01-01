# From the paper to Lean

Read [the paper](../paper/online-metric-matching.pdf) alongside the
[problem definitions](../OnlineMetricMatching/Model.lean). All paths in the module table
start under `OnlineMetricMatching.PathAllocation`. A named result
can be found by searching its linked file. The [verification guide](verification.md)
expands the input, randomness and time assumptions.

## Reading equation numbers in the source

Use this table to follow the bare equation numbers in comments under
`Charge` and `Transfer` to their statements in the paper.

| Module | Comment | Paper |
| --- | --- | --- |
| `Charge.Sampling.ReferenceCostBins` | (1) | Lemma 6, expected budget for one bin |
| `Charge.RowCharge` | (3) | (5.1) |
| `Charge.Sampling.ReferenceCost`, `Charge.Sampling.SampleRow` | (4) | (5.2) |
| `Charge.RowChargeOffer` | (5) | Lemma 8, price of one offer |
| `Charge.RowChargeSum` | (7) | (5.4) |
| `Transfer.TwoPass`, `Transfer.TwoPassScales` | (10) | (1.1) |
| `Transfer.TwoPass` | (15) | (8.1) |
| `Transfer.TwoPass`, `Transfer.TwoPassScales` | (16) | (8.2) |

The numbering in `OnlineMetricMatching.PaperResults` still refers to
the version 1 paper.

## Theorems

* **Theorem 1, expected cost.** [`Statement`](../OnlineMetricMatching/PathAllocation/Statement.lean) defines the target, including
  `logLogPower = 13`. [`matchingBoundExplicit`](../OnlineMetricMatching/PathAllocation/Cost.lean) gives one lottery
  for each placement. That one program serves all metrics and placements
  is [`polynomialMatchingBoundExplicit`](../OnlineMetricMatching/PathAllocation/PolynomialTime.lean).
  The harmonic lower bound in the introduction is an argument from the literature.
* **Theorem 2, computation.** [`polynomialMatchingBoundExplicit`](../OnlineMetricMatching/PathAllocation/PolynomialTime.lean)
  states both tape guarantees for [`ArrayTime.program`](../OnlineMetricMatching/PathAllocation/ArrayTime.lean).
  [`rationalProgramBound`](../OnlineMetricMatching/PathAllocation/BitTime.lean) adds the priced replay in
  [`RationalProgramBound`](../OnlineMetricMatching/PathAllocation/RationalBound.lean). [Verify.lean](../Verify.lean)
  fixes that program in the joint conclusion.

## Module locations for the paper table

The table in the paper gives basenames. Each link below gives the full
location. For a direct import, replace slashes in the repository path
with dots and drop `.lean`. The directory names group proofs by task.
The declaration names still start with `OnlineMetricMatching.PathAllocation`.

| Paper step | Modules |
| --- | --- |
| 1. Statements and cost | [`Statement`](../OnlineMetricMatching/PathAllocation/Statement.lean), [`Cost`](../OnlineMetricMatching/PathAllocation/Cost.lean) |
| 2. Partitions | [`RawBall`](../OnlineMetricMatching/PathAllocation/Hierarchy/RawBall.lean), [`Hierarchy`](../OnlineMetricMatching/PathAllocation/Hierarchy/Hierarchy.lean) |
| 3. First exit and names | [`HalfArc`](../OnlineMetricMatching/PathAllocation/Coverage/HalfArc.lean), [`CoverageOffers`](../OnlineMetricMatching/PathAllocation/Coverage/CoverageOffers.lean), [`RouteCode`](../OnlineMetricMatching/PathAllocation/Routes/RouteCode.lean) |
| 4. Value and price changes | [`Allocation`](../OnlineMetricMatching/PathAllocation/Lift/Allocation.lean), [`Lift`](../OnlineMetricMatching/PathAllocation/Lift/Lift.lean), [`SampleLift`](../OnlineMetricMatching/PathAllocation/Lift/SampleLift.lean) |
| 5. Deletion and charges | [`SampleDeletion`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleDeletion.lean), [`RowCharge`](../OnlineMetricMatching/PathAllocation/Charge/RowCharge.lean), [`ReferenceCost`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/ReferenceCost.lean) |
| 6. Service and precision | [`ProductRepair`](../OnlineMetricMatching/PathAllocation/Service/Feasibility/ProductRepair.lean), [`SmoothOracle`](../OnlineMetricMatching/PathAllocation/Solver/Updates/SmoothOracle.lean), [`ConcreteEngine`](../OnlineMetricMatching/PathAllocation/Service/ConcreteEngine.lean) |
| 7. Integral service | [`EnsembleTransfer`](../OnlineMetricMatching/PathAllocation/Rounding/EnsembleTransfer.lean), [`EnsembleLabels`](../OnlineMetricMatching/PathAllocation/Execution/Ensemble/EnsembleLabels.lean) |
| 8. Marks and sampling | [`OfflineBlocks`](../OnlineMetricMatching/PathAllocation/OfflineBlocks.lean), [`TwoPass`](../OnlineMetricMatching/PathAllocation/Transfer/TwoPass.lean), [`FiniteCoins`](../OnlineMetricMatching/PathAllocation/Execution/Randomness/FiniteCoins.lean) |
| 9. General metrics | [`Reduction`](../OnlineMetricMatching/PathAllocation/Transfer/Reduction.lean), [`TapePolicyLocal`](../OnlineMetricMatching/PathAllocation/Execution/Policy/TapePolicyLocal.lean), [`Driver`](../OnlineMetricMatching/PathAllocation/Execution/Policy/Driver.lean) |
| 10. Clock and replay | [`ArrayTime`](../OnlineMetricMatching/PathAllocation/ArrayTime.lean), [`FairTape`](../OnlineMetricMatching/PathAllocation/Execution/Randomness/FairTape.lean), [`BitTime`](../OnlineMetricMatching/PathAllocation/BitTime.lean), [`RationalBound`](../OnlineMetricMatching/PathAllocation/RationalBound.lean) |

## The cost proof

The coverage steps in this table use the separate laws available from
[`Cost`](../OnlineMetricMatching/PathAllocation/Cost.lean). For comparison under exact marginals, the umbrella
also imports [`Core`](../OnlineMetricMatching/PathAllocation/Core.lean). There, [`CellData.coverage_law`](../OnlineMetricMatching/PathAllocation/Coverage/CoverageLaw.lean)
gives the marginal comparison used by
[`CellData.routed_half`](../OnlineMetricMatching/PathAllocation/Coverage/PaidRoutes.lean). This separate argument
is outside the cost and command imports.

| Paper step | Where the estimate comes from |
| --- | --- |
| §2. Random partitions | [`RawBall`](../OnlineMetricMatching/PathAllocation/Hierarchy/RawBall.lean) controls a single sample. [`weighted_refined_ball` and `expected_tree_distance`](../OnlineMetricMatching/PathAllocation/Hierarchy/Hierarchy.lean) sum over refined partitions. [`SampleTree`](../OnlineMetricMatching/PathAllocation/Hierarchy/SampleTree.lean) connects the cells to a tree. |
| §3. Offers and the first exit | [`Network.extract`](../OnlineMetricMatching/PathAllocation/Coverage/HalfArc.lean) ends the trail at the first exit. [`Offers.deterministic`](../OnlineMetricMatching/PathAllocation/Coverage/Coverage.lean) packs the trails and [`Offers.coverage`](../OnlineMetricMatching/PathAllocation/Coverage/Coverage.lean) averages over two draws. [`CellData.coverage`](../OnlineMetricMatching/PathAllocation/Coverage/CoverageOffers.lean) checks the payment for each cell. [`SampleMenu`](../OnlineMetricMatching/PathAllocation/Coverage/SampleMenu.lean) provides the offers. |
| §3. From local to shared capacities | [`SeparateLaws.local_coverage`](../OnlineMetricMatching/PathAllocation/Laws/SeparateLawsCoverage.lean) uses the law at each vertex. [`SeparateLaws.perturbed`](../OnlineMetricMatching/PathAllocation/Laws/SeparateLawsCoverage.lean) controls the excesses. [`SeparateLaws.Perturbed.trimmed`](../OnlineMetricMatching/PathAllocation/Laws/SeparateLawsCoverage.lean) removes excess mass and [`SeparateLaws.Perturbed.half`](../OnlineMetricMatching/PathAllocation/Laws/SeparateLawsCoverage.lean) bounds a maximizing allocation below by half the variation minus the allowance. |
| §§3–5. Where Cost uses coverage | [`SeparateLaws.Perturbed.lift`](../OnlineMetricMatching/PathAllocation/Lift/SeparateLawsLift.lean) carries the allowance into price extension. [`SampleLift.perturbed`](../OnlineMetricMatching/PathAllocation/Lift/SampleLiftCoverage.lean) verifies the sampled hypotheses. [`SampleLift.largest`](../OnlineMetricMatching/PathAllocation/Lift/SampleLift.lean) extends the price for [`SampleDeletion.from_feasible`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleDeletion.lean) and [`SampleDeletion.reply`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleDeletion.lean). |
| §3. Naming the terminal | [`terminal_code`](../OnlineMetricMatching/PathAllocation/Routes/Code.lean) bounds the price of a prefix. [`routed_code`](../OnlineMetricMatching/PathAllocation/Routes/RouteCode.lean) applies the code to a paid path. |
| §3. Total offer budget | [`OfferBudget`](../OnlineMetricMatching/PathAllocation/Coverage/OfferBudget.lean) sums the scale estimates. [`expected_budget_ceil`](../OnlineMetricMatching/PathAllocation/Hierarchy/SampleTreeBudget.lean) handles the rounded logarithms. |
| §4. Allocation and prices | [`Concavity`](../OnlineMetricMatching/PathAllocation/Lift/Concavity.lean) and [`AllocationOptimization`](../OnlineMetricMatching/PathAllocation/Lift/AllocationOptimization.lean) control the reward. [`lift_with_error`](../OnlineMetricMatching/PathAllocation/Lift/Lift.lean) gives the price comparison and [`LiftShrink`](../OnlineMetricMatching/PathAllocation/Lift/LiftShrink.lean) handles shrinking support. [`SampleLift`](../OnlineMetricMatching/PathAllocation/Lift/SampleLift.lean) supplies the sampled data. |
| §5. Comparing successive prefixes | [`Row.comparison`](../OnlineMetricMatching/PathAllocation/Charge/RowCharge.lean) isolates the charge of one row. [`SeparateLawsDeletion`](../OnlineMetricMatching/PathAllocation/Laws/SeparateLawsDeletion.lean) supplies count couplings. [`comparison_tails`](../OnlineMetricMatching/PathAllocation/Charge/ChargeModulus.lean) allows disagreement between cells. [`reply`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleDeletion.lean) combines those estimates. |
| §5. Paying for the mark | [`ReferenceCost`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/ReferenceCost.lean) controls the reference distribution. [`charge_sum`](../OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleRow.lean) gives the expected comparison bound with the mark fixed before sampling. |
| §6. A pure reply | [`EnvelopeReply`](../OnlineMetricMatching/PathAllocation/Service/EnvelopeReply.lean) handles feasible laws. [`CountCoordinates`](../OnlineMetricMatching/PathAllocation/Service/Feasibility/CountCoordinates.lean), [`FlowCoordinatesRepair`](../OnlineMetricMatching/PathAllocation/Service/Feasibility/FlowCoordinatesRepair.lean) and [`ProductRepair`](../OnlineMetricMatching/PathAllocation/Service/Feasibility/ProductRepair.lean) control the penalties. [`witness`](../OnlineMetricMatching/PathAllocation/Solver/GameWitness.lean) proves the pure-reply inequality. |
| §6. Precision and probability updates | [`GameExpansion`](../OnlineMetricMatching/PathAllocation/Solver/GameExpansion.lean) decomposes the payoff. [`RewardPlanes`](../OnlineMetricMatching/PathAllocation/Solver/Payoff/RewardPlanes.lean) and [`SmoothOracle`](../OnlineMetricMatching/PathAllocation/Solver/Updates/SmoothOracle.lean) give the rounded updates. [`SolverCaps`](../OnlineMetricMatching/PathAllocation/Solver/SolverCaps.lean) and [`SolverSettings`](../OnlineMetricMatching/PathAllocation/Solver/SolverSettings.lean) bound the parameters. [`averaged_service` and `grid_service`](../OnlineMetricMatching/PathAllocation/Solver/Updates/ProbabilityUpdates.lean) control the mixture and the service grid. |
| §6. Physical stock | [`ticks_upper`](../OnlineMetricMatching/PathAllocation/Service/GameTicks.lean) certifies service. [`TransportTrace`](../OnlineMetricMatching/PathAllocation/Service/Transport/TransportTrace.lean) and [`comparison`](../OnlineMetricMatching/PathAllocation/Service/SampleTrajectory.lean) account for pooling and withdrawal. [`ConcreteEngine`](../OnlineMetricMatching/PathAllocation/Service/ConcreteEngine.lean) supplies the explicit solver. |
| §7. Integral rounding | [`EnsembleSwap`](../OnlineMetricMatching/PathAllocation/Rounding/EnsembleSwap.lean) and [`EnsembleTransfer`](../OnlineMetricMatching/PathAllocation/Rounding/EnsembleTransfer.lean) move the assignments. [`expected_cost`](../OnlineMetricMatching/PathAllocation/Rounding/MarkedEnsemble.lean) pays for the selected integral row. [`primitive`](../OnlineMetricMatching/PathAllocation/Service/SamplePrimitive.lean) closes the marked bound. |
| §8. Marks and rearrangement | [`OnlineMarks`](../OnlineMetricMatching/PathAllocation/Marks/OnlineMarks.lean) controls spending. [`certificate_exists`](../OnlineMetricMatching/PathAllocation/OfflineBlocks.lean) and [`Certificate.rearrange`](../OnlineMetricMatching/PathAllocation/OfflineRearrange.lean) change the comparison. Only [`OnlineMarker`](../OnlineMetricMatching/PathAllocation/Marks/OnlineMarker.lean) needs to produce marks during service. |
| §8. Independent passes and bounded randomness | [`conditional` and `fullPositive`](../OnlineMetricMatching/PathAllocation/Transfer/TwoPass.lean) combine simulation and service. [`FiniteCoins`](../OnlineMetricMatching/PathAllocation/Execution/Randomness/FiniteCoins.lean) and [`TapePolicyLaw`](../OnlineMetricMatching/PathAllocation/Execution/Policy/TapePolicyLaw.lean) connect finite draws to the ideal law. |
| §9. Arbitrary distances and unknown length | [`competitive_of_full` and `matchingBound_of_integer`](../OnlineMetricMatching/PathAllocation/Transfer/Reduction.lean) cover padding and changes of scale. [`CostBridge`](../OnlineMetricMatching/PathAllocation/Transfer/CostBridge.lean) and [`EngineSupply`](../OnlineMetricMatching/PathAllocation/Transfer/EngineSupply.lean) complete the cost proof. [`solves_of_finite`](../OnlineMetricMatching/PathAllocation/Statement.lean) transports the program guarantee to arbitrary metric spaces. |

## The program and its cost

| Paper step | Where to check it |
| --- | --- |
| §10. Compute a service decision | [`ArraySolverProgram`](../OnlineMetricMatching/PathAllocation/Execution/Solver/ArraySolverProgram.lean) implements the updates. [`ArrayBatch`](../OnlineMetricMatching/PathAllocation/Execution/Passes/ArrayBatch.lean) runs the service ticks and [`ArrayChronologyPass`](../OnlineMetricMatching/PathAllocation/Execution/Passes/ArrayChronologyPass.lean) processes a prefix. |
| §10. Combine both passes | [`ArrayPassSpecCompose`](../OnlineMetricMatching/PathAllocation/Execution/Passes/ArrayPassSpecCompose.lean) inserts [`ArrayMarkProgram`](../OnlineMetricMatching/PathAllocation/Execution/Marks/ArrayMarkProgram.lean). [`implementation`](../OnlineMetricMatching/PathAllocation/ArrayTime.lean) checks the command against the policy. [`Driver`](../OnlineMetricMatching/PathAllocation/Execution/Policy/Driver.lean) connects a component policy to the [original machine](../OnlineMetricMatching/RunningTime/Machine.lean). |
| §10. Two laws on tapes | [`transcript`](../OnlineMetricMatching/PathAllocation/Execution/Randomness/FairTape.lean) identifies the output labels under thresholding. A real draw may remain in memory even when the returned labels agree. |
| §10. Register bounds | [`InputGrid`](../OnlineMetricMatching/PathAllocation/Audit/Scalars/InputGrid.lean) controls distance denominators. [`OracleBits`](../OnlineMetricMatching/PathAllocation/Audit/Scalars/OracleBits.lean) bounds solver intermediates. [`ArrayTableBound`](../OnlineMetricMatching/PathAllocation/Audit/Tables/ArrayTableBound.lean) and [`ArrayCleanPacket`](../OnlineMetricMatching/PathAllocation/Audit/Game/ArrayCleanPacket.lean) control table writes. [`BitDriverAudit`](../OnlineMetricMatching/PathAllocation/Audit/Driver/BitDriverAudit.lean) proves the history bound. |
| §10. Price and replay | [`Trace.priced`](../OnlineMetricMatching/PathAllocation/Replay/BitPricing.lean) charges executed instructions. [`PricedHistory.polynomial`](../OnlineMetricMatching/PathAllocation/Replay/BitPricedHistory.lean) sums the bill. [`replay_history`](../OnlineMetricMatching/PathAllocation/Replay/RationalProgram.lean) proves agreement of states and labels. |

For a trace through one update, use the [module guide](../OnlineMetricMatching/PathAllocation/README.md).
The [earlier theorem map](https://github.com/abenenson/online-metric-matching/blob/v1.0.0/docs/paper-map.md)
applies to the previous paper and the unchanged exponent $4/3$ results.
