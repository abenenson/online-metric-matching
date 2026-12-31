# A $(\log k)^{4/3+o(1)}$-competitive algorithm for online metric matching

[![Lean CI](https://github.com/abenenson/online-metric-matching/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/online-metric-matching/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/online-metric-matching)](https://github.com/abenenson/online-metric-matching/releases/latest)

**One [polynomial-time randomized online algorithm](OnlineMetricMatching/PaperResults.lean), counting operations on exact reals rather than bit operations, works for every placement of $k$ server copies in every metric space and achieves a competitive ratio of $(\log k)^{4/3+o(1)}$ in expectation for every fixed sequence of at most $k$ requests.**

[Paper (PDF)](paper/online-metric-matching.pdf) · [TeX source](paper/online-metric-matching.tex) · [Verification](docs/verification.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

## The result

Place $k \ge 1$ labeled server copies in any metric space. Copies may share
a location. Each request must be assigned immediately and irrevocably to an
unused copy. How much extra distance does this cost compared with knowing
the whole sequence in advance?

Write $K = 10 + \ln k$ and let $\mathrm{OPT}$ be the minimum total distance
with the sequence known in advance. One program works for every placement
and satisfies

$$
\mathbb E[\mathrm{cost}] \le C K^{4/3}(1+\ln K)^{11} \cdot \mathrm{OPT}.
$$

The constant $C$ is absolute. The expectation is over the algorithm's own
randomness. The bound includes sequences with zero offline cost.

The program runs in polynomial time. On every random tape, setup and all
arrivals together take at most
$A(k+1)^d$ steps for absolute constants $A$ and $d$ in the
[real RAM model](OnlineMetricMatching/RunningTime/Machine.lean).
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.
Lean 4 proves both guarantees in
[`OnlineMetricMatching.PaperResults.polynomialMatchingBound`](OnlineMetricMatching/PaperResults.lean).

For the cost bound alone,
[`OnlineMetricMatching.PaperResults.matchingBound`](OnlineMetricMatching/PaperResults.lean)
gives the displayed inequality in the finite lottery model. For each placement a single
lottery works for every feasible request sequence.

## Picture of the argument

Two nearby sites can lie on opposite sides of a tree split. Sending a request
straight down the tree can then turn a short trip into a long one. A guide
can redirect that request to the other side **before** the tree assigns a copy.

Within each component, after projection and rescaling, the rule works as follows.

1. **Build a random tree.** A shared threshold measures [local ball growth](OnlineMetricMatching/GrowthAndCuts/SharedThreshold.lean).
   Growth determines where a guide may change. A common random offset
   selects the changes, dividing each path into turns. At each split,
   [centers compete](OnlineMetricMatching/SplitCompetition/ColorCoins.lean) for nearby sites.
2. **Ask the guides.** There is one guide per turn number. Each sees the
   original requests and maintains a [priced matching of each prefix](OnlineMetricMatching/Guides/NestedMatching.lean).
   Its new occupied copy gives a recommendation. The prices reuse the
   random draws from the tree. Differentiating the [change in optimum](OnlineMetricMatching/Guides/IncrementDerivative.lean)
   tells us how often the request and recommendation separate.
3. **Move at most once.** At each split, compare the request with the
   recommendation of the guide for that turn. Take the highest split
   where the two first separate and [move to that recommendation](OnlineMetricMatching/Redirection/HighestSplit.lean).
   If there is no such split, stay put. Only the [tree rule](OnlineMetricMatching/TreeRule/RecursiveCost.lean)
   commits a real copy, so different guides can safely recommend the same one.

For the cost comparison, use one offline matching in every guide metric.
[Lemma 11](OnlineMetricMatching/GuideCosts/ExpectedDistance.lean) bounds what
all guides together charge to one edge of that matching.

## Paper

The [paper](paper/online-metric-matching.pdf) gives the online rule in Section 3.
Section 11 explains how the [program](OnlineMetricMatching/RunningTime.lean)
implements the rule and accounts for the work on each arrival.
The [paper map](docs/paper-map.md) follows the proof into the library.
The [verification table](docs/verification.md) lists the Lean declarations for
Theorem 1 and Lemmas 2–14.

## How to check

Use the Lean version in [lean-toolchain](lean-toolchain) and the Mathlib revision
pinned in [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
bash scripts/check.sh
```

The default build includes [Verify.lean](Verify.lean). It checks the expanded
statements and the two-copy example, guards the axiom reports and checks the
dependencies of every declaration in the library, including private and generated
declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The check script also runs the [audit](scripts/audit.py), which compares the source
and kernel inventories and checks the binder counts and unused arguments of the
[main statements](scripts/statements.txt) and [auxiliary results](scripts/auxiliary.txt).

[Challenge.lean](Challenge.lean) restates the machine, the uniform program theorem
and the explicit cost theorem over Mathlib alone.
[`comparator.json`](comparator.json) selects both statements for comparison.
The two intentional `sorry` proofs mark the challenges. This separate target
is outside the default build and the library audit. No proof module imports it.

To use this release in another project, add the following to `lakefile.toml`.

```toml
[[require]]
name = "online_metric_matching"
git = "https://github.com/abenenson/online-metric-matching.git"
rev = "v1.0.0"
```

For example, specialize to two copies while retaining a uniform constant, even if
both copies are at the same point.

```lean
import OnlineMetricMatching

open OnlineMetricMatching

example : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X]
    (v : Fin 2 → X), ∃ p : Algorithm X (Fin 2),
      Competitive v p (C * (10 + Real.log 2) ^ (4 / 3 : ℝ) *
        (1 + Real.log (10 + Real.log 2)) ^ 11) := by
  obtain ⟨C, hC, bound⟩ := EveryMetric.matchingBound
  exact ⟨C, hC, fun X _ v ↦ bound X 2 (by decide) v⟩
```

## Credit

[Meyerson, Nanavati and Poplawski (2006)](https://doi.org/10.1145/1109557.1109662)
gave $O(\log^3 k)$ for general metrics.
[Bansal, Buchbinder, Gupta and Naor (2007)](https://doi.org/10.1007/978-3-540-75520-3_47)
improved it to $O(\log^2 k)$. [Harada](https://hexagonmath.org/2612.08569v1) gave, in a December 2026 preprint,
$O((\log k/\log\log k)^2)$, also with $k$ replaced by the number of distinct server sites.
In terms of the number of copies, the theorem here lowers the exponent of $\log k$
to $4/3$, up to powers of $\log\log k$. The improvement is asymptotic. The
[best known lower bound](https://doi.org/10.1145/1109557.1109662) is $\Omega(\log k)$.

The proof builds on the random trees of
[Fakcharoenphol, Rao and Talwar](https://doi.org/10.1016/j.jcss.2004.04.011),
the random splitting methods of [Bartal](https://doi.org/10.1109/SFCS.1996.548477)
and [Miller, Peng and Xu](https://arxiv.org/abs/1307.3692),
the alternating-path rule of [Khuller, Mitchell and Vazirani](https://www.cs.umd.edu/users/samir/grant/icalp91.pdf),
the reassignment framework of [Bansal, Buchbinder, Gupta and Naor](https://doi.org/10.1007/978-3-540-75520-3_47),
the local reassignments of [Gor, Roy and Varadarajan](https://arxiv.org/abs/2609.25292v3),
and the random prices on the line of [Gor and Roy](https://arxiv.org/abs/2612.47451v1)
and [Peng and Wu](https://doi.org/10.5281/zenodo.25758166).

Harada's algorithm also uses local ball growth to choose levels, arranges for nearby points to make the same choices with high probability, and uses random prices in which nearby children share draws at large scales. Harada differentiates the increment of a priced matching optimum.

In the algorithm here, auxiliary matchings on the server sites, using modified distances, redirect requests before the tree serves them. Their prices reuse the draws that split the tree, so a short move in the original metric can save a long trip on the tree.

## Citation

Please cite Adam Benenson, "A $(\log k)^{4/3+o(1)}$-competitive algorithm for
online metric matching" (2026), and the Lean formalization, version 1.0.0.
For a proof check, include the commit you used. See [CITATION.cff](CITATION.cff)
for the citation metadata and [LICENSE](LICENSE) for the Apache 2.0 license.
