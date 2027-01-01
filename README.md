# A $(\log k)^{1+o(1)}$-competitive algorithm for online metric matching

[![Lean CI](https://github.com/abenenson/online-metric-matching/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/online-metric-matching/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/online-metric-matching)](https://github.com/abenenson/online-metric-matching/releases/latest)

**One randomized program matches requests online in any metric space with expected cost at most $C K(1+\ln K)^{13}$ times the offline optimum, where $K=10+\ln k$.**

Together with the [classical logarithmic lower bound](https://doi.org/10.1145/1109557.1109662),
this settles the leading exponent at one. Whether a competitive ratio of
$O(\log k)$ is possible remains open. The constants in this proof are enormous.

[Paper (PDF)](paper/online-metric-matching.pdf) · [TeX source](paper/online-metric-matching.tex) · [Proof map](docs/paper-map.md) · [Verification](docs/verification.md) · [Citation](CITATION.cff)

## Read the theorem

Place $k\ge 1$ labeled server copies in any metric space. Copies may coincide.
Each request must take an unused copy immediately and irrevocably. Fix any
sequence of zero to $k$ requests independently of the program's random tape.
The program sees requests as they arrive, without knowing the final length.
Compare its total distance with the minimum over injections of that sequence
into the labels. The constant $C$ is universal. There is no additive cost,
including when the minimum is zero.

Start with the [matching model](OnlineMetricMatching/Model.lean) and the
[statements](OnlineMetricMatching/PathAllocation/Statement.lean).
Choose how much of the proof to import.

| Goal | Import | Declaration in `OnlineMetricMatching.PathAllocation` |
| --- | --- | --- |
| Expected cost of one lottery per placement | `OnlineMetricMatching.PathAllocation.Cost` | [`matchingBoundExplicit`](OnlineMetricMatching/PathAllocation/Cost.lean) |
| One fixed program with both tape laws | `OnlineMetricMatching.PathAllocation.PolynomialTime` | [`polynomialMatchingBoundExplicit`](OnlineMetricMatching/PathAllocation/PolynomialTime.lean) |
| Include rational replay and its price | `OnlineMetricMatching.PathAllocation.Time` | [`rationalProgramBound`](OnlineMetricMatching/PathAllocation/BitTime.lean) |
| Both generations of results | `OnlineMetricMatching` | [Main import](OnlineMetricMatching.lean) and [client](Verify.lean) |

The [program](OnlineMetricMatching/PathAllocation/ArrayTime.lean) takes
polynomially many steps on **every tape** in the [exact real RAM](OnlineMetricMatching/RunningTime/Machine.lean).
Polynomial time here means polynomially many operations on exact reals,
not polynomially many bit operations.
The cost bound holds in expectation for independent uniforms or a uniformly
random binary word of the same polynomial length.

For rational distance tables and each binary word, [rational execution](OnlineMetricMatching/PathAllocation/RationalBound.lean)
gives the same labels and, after casting, the same final state as real
execution on that word embedded as zeros and ones.
If all reduced input numerators in absolute value and
denominators are at most $2^b$, the [charge](OnlineMetricMatching/PathAllocation/Replay/BitPricing.lean)
is polynomial in $k+b$. The tariff allows for scans and arithmetic.
Lean proves this bound under the stated prices. Deriving those prices from
the bit steps of a binary machine is outside the proof. The formalization
does not provide a runnable binary.

## Where the improvement comes from

Two possible assignments of the requests so far can leave different numbers
of free copies in the same part of the space. Follow a path alternating
between their matching edges. A difference in free counts forces a path
across the boundary. Cutting it at the first exit identifies which requests
can account for the difference and how far they traveled.

The [coverage argument](OnlineMetricMatching/PathAllocation/Coverage/Coverage.lean)
lets several requests contribute to the same vacancy.
[Trimming the allocation](OnlineMetricMatching/PathAllocation/Laws/SeparateLawsCoverage.lean)
accounts for differences between local assignment laws. A
[price comparison](OnlineMetricMatching/PathAllocation/Lift/SeparateLawsLift.lean) and
[deletion of the newest request](OnlineMetricMatching/PathAllocation/Charge/Sampling/SampleDeletion.lean)
turn that accounting into a bound for one arrival. The algorithm uses
[probability updates](OnlineMetricMatching/PathAllocation/Solver/Updates/ProbabilityUpdates.lean)
and [online rounding](OnlineMetricMatching/PathAllocation/Rounding/MarkedEnsemble.lean).
The alternative assignments are comparisons in the proof. Earlier output
labels stay fixed.

The [proof map](docs/paper-map.md) follows the paper one step at a time.
The [module guide](OnlineMetricMatching/PathAllocation/README.md) separates
the cost argument, program construction and price calculation.

## Reproduce the checks

The proofs use Lean 4 and [Mathlib](https://leanprover-community.github.io/mathlib4_docs/).
Use the [pinned toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json).
Run the full check from the repository root.

```sh
bash scripts/check.sh
```

To compare the two statements with the library proofs, run the following
command on Linux. It requires `bubblewrap` with either unprivileged user
namespaces or a setuid-root installation.

```sh
lake comparator
```

This uses Lean’s own kernel. `Challenge.lean` states both results over Mathlib alone.
The [comparison](comparator.json) pairs the finite-lottery cost bound and
the real-tape program bound in [Challenge.lean](Challenge.lean) with their
proofs in `OnlineMetricMatching`. Each of the two intentional `sorry`
placeholders in the challenge is guarded by `#guard_msgs`.

The [verification guide](docs/verification.md#checking-the-exports) gives
the export commands, SHA-256 digests and resource measurements for the
additional checks.

For the cost theorem alone, run
`lake build --wfail OnlineMetricMatching.PathAllocation.Cost`.
The full check also builds [Verify.lean](Verify.lean), checks the axioms of
every imported library declaration, including private and generated ones,
and runs the [source and kernel audit](scripts/audit.py). The allowed axioms
are `propext`, `Classical.choice` and `Quot.sound`.

For a Lake dependency, add this entry to `lakefile.toml`.

```toml
[[require]]
name = "online_metric_matching"
git = "https://github.com/abenenson/online-metric-matching.git"
rev = "v2.0.0"
```

Here is the specialization to two copies, including two at the same point.
The full check compiles this example.

```lean
import OnlineMetricMatching

open OnlineMetricMatching

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X]
    (v : Fin 2 → X), ∃ p : Algorithm X (Fin 2),
      Competitive v p (C * (10 + Real.log 2) *
        (1 + Real.log (10 + Real.log 2)) ^ (13 : ℕ)) := by
  obtain ⟨C, hC, bound⟩ := PathAllocation.matchingBound
  exact ⟨C, hC, fun X _ v ↦ bound X 2 (by decide) v⟩
```

## Earlier results and credit

The [version 1 paper](https://doi.org/10.5281/zenodo.25834945) proves a
$C K^{4/3}(1+\ln K)^{11}$ bound. Its
[arbitrary-metric statements](OnlineMetricMatching/EveryMetric.lean) and
[paper-order declarations](OnlineMetricMatching/PaperResults.lean) are still
available under their original names. The [verification guide](docs/verification.md)
maps the two sets of statements. The [comparison task](Challenge.lean)
covers the current cost and real-tape program bounds. Version 1.0.0
[compared the earlier statements](https://github.com/abenenson/online-metric-matching/blob/v1.0.0/Challenge.lean).

[Meyerson, Nanavati and Poplawski](https://doi.org/10.1145/1109557.1109662)
gave a logarithmic lower bound on the uniform metric and an $O(\log^3 k)$
upper bound. [Bansal, Buchbinder, Gupta and Naor](https://doi.org/10.1007/978-3-540-75520-3_47)
gave an $O(\log^2 k)$ upper bound.
[Harada](https://hexagonmath.org/2612.08569v1) gave an
$O((\log s/\log\log s)^2)$ bound, where $s$ is the number of distinct
server sites.
The [paper](paper/online-metric-matching.pdf) discusses these results,
the related special cases and the tools used here.

## Citation

Adam Benenson, "A $(\log k)^{1+o(1)}$-competitive algorithm for online metric matching"
(2027), version 2.0.0. See [CITATION.cff](CITATION.cff) for metadata.
For a proof check, include the commit you used. [Apache 2.0 license](LICENSE).
