# Verifying running time and expected cost

Run the following command from the root of the checkout.

```sh
bash scripts/check.sh
```

The [toolchain](../lean-toolchain) selects Lean 4.36.0. The
[Lake manifest](../lake-manifest.json) pins Mathlib at revision `fc4f59e577fe`.
The script needs Bash, Python 3.10 or later and the Lean toolchain with Lake.

## What Lean checks

Theorem 1 of the [paper](../paper/online-metric-matching.pdf) is
[`OnlineMetricMatching.PaperResults.polynomialMatchingBound`](../OnlineMetricMatching/PaperResults.lean).
The statement chooses one program and constants before quantifying over
all metric spaces, copy counts and placements. Copies may share points.
A request can be any point in the space.

* On every tape, [`Realizes`](../OnlineMetricMatching/RunningTime/Guarantee.lean)
  requires a legal assignment on all prefixes and at most $A(k+1)^d$ total
  steps, including setup and all arrivals.
  The [interpreter](../OnlineMetricMatching/RunningTime/Machine.lean) counts
  the steps.
  Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.
* For each fixed feasible history, `Solves` requires measurable outputs and
  integrable cost under independent uniform draws. The expected cost is at
  most $C K^{4/3}(1+\ln K)^{11}$ times the offline optimum, with $K=10+\ln k$.

Section 11 describes the implementation. The
[entry module](../OnlineMetricMatching/RunningTime.lean) gives a reading order
for its proof. [EveryMetric.lean](../OnlineMetricMatching/EveryMetric.lean)
extends the program guarantee to every metric space. On each history the
program queries only distances between server sites and arriving requests
or between two server sites. Restricting the metric to these points
preserves the entire run.

The separate [explicit cost theorem](../OnlineMetricMatching/PaperResults.lean)
`PaperResults.matchingBound` gives the same ratio in the finite lottery model.
`EveryMetric.matchingBound` applies the guide estimates on the occupied sites,
so the ambient space need not be finite.

Use `import OnlineMetricMatching.PaperResults` for the paper statements, or
`import OnlineMetricMatching` for the whole library. The
[model](../OnlineMetricMatching/Model.lean) defines the following terms.

* A placement `v : Fin k → X` maps copy labels to sites. A history `x : Fin n → X`
  lists the newest request first. Extending it prepends one entry.
* A `Rule` assigns distinct labels to the requests. Its `past` field says that
  dropping the new assignment recovers the previous assignments exactly.
* An `Algorithm` is a finite lottery over rules. Its `expected` cost averages the
  sum of request-to-server distances over that lottery.
* `opt v x` minimizes the same sum over injections into the labels, with the whole
  history available. The lemma `exists_optimal` proves attainment for feasible lengths.
* `Competitive v p R` bounds the expected cost of one algorithm on every feasible
  history by $R$ times that history's optimum. The cost theorem chooses one
  lottery per placement before quantifying over histories.

## Statements in paper order

The names below belong to `OnlineMetricMatching.PaperResults`.
[Open the module](../OnlineMetricMatching/PaperResults.lean) to see all hypotheses
and conclusions together. The [paper map](paper-map.md) gives the underlying
files, including definitions and intermediate estimates for equations (1)–(21).

| Paper | What to check | Declaration |
| --- | --- | --- |
| Theorem 1, §§1 and 11 | One program, worst-case total time and expected cost | `polynomialMatchingBound` |
| Theorem 1, cost alone | One algorithm per placement in the finite lottery model | `matchingBound` |
| Lemma 2 | Replay on occupied sites and projection from the original space | `replay_at_bounded_aspect` |
| Lemma 3, (1) | A measurably selected coin and the full upper-face budget | `winning_intervals` |
| Lemma 3 | One fixed coin and its own weighted upper face | `fixed_coordinate` |
| Lemma 4, (2) | Total growth and expected variation on an edge | `growth_and_variation` |
| Lemma 5 | Length and number of turns at one site | `turn_length_and_count` |
| Lemma 6 | Common guide at a node and distinct coins at first separation | `node_geometry` |
| Lemma 7, (5) | Cost of the private tree rule conditional on the hierarchy and input | `local_tree_cost` |
| Lemma 8, (6) | Path cost below a cut, with a sixth power of Λ | `path_below_cut` |
| Lemma 9 | Mean weight over the common offset, at most 11m | `mean_weight` |
| Lemma 10, (10) | Growth at a disagreement in cut or turn number | `growth_at_disagreement` |
| Lemma 11, (11) | Expected sum of auxiliary distances on a fixed edge | `sum_guideDist_le` |
| Lemma 12, (14) | Nested optimal sets, absolute continuity and the derivative of an increment | `prefix_optimum_derivative` |
| Lemma 13, (15)–(17) | One budget for separation and the signed change of stop | `separation_and_stop` |
| (18) | Motion plus 32 times the tree bill after redirection | `redirected_cost` |
| Lemma 14, (19) | One factor for travel and both endpoint payments | `redirection_charges` |
| (20) | Charge at either endpoint with factor q + 2 | `endpoint_charge` |
| Lemma 14, (21) | Nonnegative lower payment, equal to the destination stop for an eligible split | `stop_payment` |

For (21), if this guide made the move then its split was eligible, so equality
applies. Otherwise the left side of (21) is zero and nonnegativity suffices.

## What the command checks

1. [The shell script](../scripts/check.sh) rejects unfinished proofs, new axioms
   and specified execution shortcuts in the library and verifier. It runs
   `lake build --wfail`, treating warnings as errors.
2. The default build includes [Verify.lean](../Verify.lean). It typechecks the
   expanded bounds and a two-copy example. It checks the axiom dependencies of
   all library declarations, including private and generated ones. Only
   `propext`, `Classical.choice` and `Quot.sound` are allowed.
3. [The audit](../scripts/audit.py) checks that the root import reaches every
   library module, compares the source and kernel inventories, and checks
   the binder counts and argument use of the [main](../scripts/statements.txt)
   and [auxiliary](../scripts/auxiliary.txt) statements.

The [running-time entry module](../OnlineMetricMatching/RunningTime.lean)
also imports four sets of dependency checks. [ModelChecks](../OnlineMetricMatching/RunningTime/ModelChecks.lean)
checks the interpreter bounds and a worked example with two copies.
[PathChecks](../OnlineMetricMatching/RunningTime/PathChecks.lean) covers optimal
prefix matching, step counts and replay.
[ResponseChecks](../OnlineMetricMatching/RunningTime/ReplayCommands/ResponseChecks.lean)
checks the replay command and its distribution.
[Tree checks](../OnlineMetricMatching/RunningTime/TreeCommands/Checks.lean)
cover the tree implementation.

[Challenge.lean](../Challenge.lean) restates the machine and both theorem statements
using only Mathlib. The [comparator configuration](../comparator.json) names
the uniform program theorem and the explicit cost theorem. Each `sorry`
marks one proof to be checked. This target is separate from the library,
default build and audit.

## Release timestamps

The signed checksum list and RFC 3161 evidence are in `timestamps/` at the
repository root. Authenticate the two certificate roots independently, then
check both replies against the list and the original query from the root of the checkout.

```sh
set -eu
sha256sum -c timestamps/manifest.txt
for name in digicert freetsa; do
  openssl ts -verify -CAfile "timestamps/$name.pem" -data timestamps/manifest.txt -in "timestamps/$name.tsr"
  openssl ts -verify -CAfile "timestamps/$name.pem" -queryfile timestamps/query.tsq -in "timestamps/$name.tsr"
done
```

A timestamp shows that the listed digests existed by the time of the grant.
Lean checks the proof separately.
