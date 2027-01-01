# What Lean checks

Use [Lean 4.36.0](../lean-toolchain) with the [pinned dependencies](../lake-manifest.json).
The full check needs Bash, Python 3.10 or later, Lean and Lake. Run the
following commands from the repository root, choosing the first for the
cost theorem alone or the second for the full check.

```sh
lake build --wfail OnlineMetricMatching.PathAllocation.Cost
bash scripts/check.sh
```

## Read the quantifiers first

[Model.lean](../OnlineMetricMatching/Model.lean) defines the problem. An
input is a placement `v : Fin k → X` and a request sequence `x : Fin n → X`.
The label set distinguishes coincident copies. A `Rule` returns labels.
Its `legal` field requires an injection and its `past` field preserves all
previous answers when one more request arrives. Lean stores the newest
request first. Recursion processes the older prefix first.

A finite lottery over rules is an `Algorithm`. The comparison is with
`opt`, the minimum cost over assignments to distinct labels. In
`Competitive`, the same lottery must work for every fixed request sequence.
An adversary that observes the random choices before fixing the requests
is outside this statement.

The following names have prefix `OnlineMetricMatching.PathAllocation`.
The ratio uses the natural number `logLogPower` in [`Statement`](../OnlineMetricMatching/PathAllocation/Statement.lean).
[Verify.lean](../Verify.lean) specializes it to the literal number 13.

| Declaration | What to inspect |
| --- | --- |
| [`matchingBound`](../OnlineMetricMatching/PathAllocation/Cost.lean) | A positive absolute coefficient precedes the metric space, copy count and placement. |
| [`matchingBoundExplicit`](../OnlineMetricMatching/PathAllocation/Cost.lean) | One lottery precedes the length, requests and feasibility proof. Length zero and optimum zero are included. |
| [`polynomialMatchingBound`](../OnlineMetricMatching/PathAllocation/PolynomialTime.lean) | One program and one polynomial work in [the original machine model](../OnlineMetricMatching/RunningTime/Guarantee.lean) on every metric space in `Type`. |
| [`polynomialMatchingBoundExplicit`](../OnlineMetricMatching/PathAllocation/PolynomialTime.lean) | Fix [`ArrayTime.program`](../OnlineMetricMatching/PathAllocation/ArrayTime.lean). Both independent uniform reals and a uniform binary word have the expected cost guarantee. |
| [`bitProgramBound`](../OnlineMetricMatching/PathAllocation/BitTime.lean) | Each fair word also has a bounded execution history when the distance tables meet [`FitsInput`](../OnlineMetricMatching/PathAllocation/Audit/History/BitProgram.lean). |
| [`rationalProgramBound`](../OnlineMetricMatching/PathAllocation/BitTime.lean) | The [joint statement](../OnlineMetricMatching/PathAllocation/RationalBound.lean) adds exact rational execution and a polynomial charge for that history. |

The joint statement quantifies over programs. To check the witness directly,
[ProgramExample.named](../Verify.lean) proves the joint conclusion for
`ArrayTime.program`. Its cost bound holds on all metrics, even when rational
tables are unavailable. The height hypothesis enters only for the history,
its price and its rational replay.

## The price of a run

For a placement of $k$ copies and a prefix of length $n$, supply the $k$
by $k$ table of copy distances at setup and the $k$ distances from each
new request to the copies when it arrives. No request-to-request table is
needed. For a height bound $b$, each reduced fraction must have absolute
numerator and positive denominator at most $2^b$. See [`FitsInput.tables`](../OnlineMetricMatching/PathAllocation/RationalBound.lean)
and [`fitsInput_of_tables`](../OnlineMetricMatching/PathAllocation/Replay/RationalProgram.lean) for the two directions.

* The [RAM](../OnlineMetricMatching/RunningTime/Machine.lean) counts ticks.
  Its bound covers setup and all arrivals on every tape, including receipt
  and delivery of the answers. The clock $T=A(k+1)^d$ also sets the length
  of the random word.
* [`BitTrace`](../OnlineMetricMatching/PathAllocation/Audit/History/BitTrace.lean) checks the executed path, including intermediate register
  contents. [`historyWidth`](../OnlineMetricMatching/PathAllocation/Replay/BitPricedHistory.lean) combines bounds for the fixed
  code, input, clock and rational heights. For width parameter $W$ the bill
  is elapsed ticks times [`tickPrice W`](../OnlineMetricMatching/PathAllocation/Replay/BitPricing.lean). The price reserves
  bank scans, control, input, output and [rational arithmetic](../OnlineMetricMatching/PathAllocation/Replay/RationalSizes.lean).
  The total bill is polynomial in $k+b$.
* [`replay_history`](../OnlineMetricMatching/PathAllocation/Replay/RationalProgram.lean) checks the same code on rational
  inputs. It produces the same labels and the same final state after
  embedding the rational registers into the reals.

These are theorems about the specified machine and tariff. Validating that
tariff against elementary binary instructions, constructing or checking the
input metric, and generating the random bits are outside the proof. The
program fixes a large cutoff and a clearing depth by existence proofs.
The results give no practical choice of constants or extracted executable.

## Earlier interfaces

All rows in this table are under `OnlineMetricMatching`. The earlier proof
has ratio $C K^{4/3}(1+\ln K)^{11}$, with $K=10+\ln k$.

| Earlier declarations | Current declarations |
| --- | --- |
| [`EveryMetric.matchingBound`](../OnlineMetricMatching/EveryMetric.lean), [`PaperResults.matchingBound`](../OnlineMetricMatching/PaperResults.lean) | [`PathAllocation.matchingBound`](../OnlineMetricMatching/PathAllocation/Cost.lean) |
| [`EveryMetric.polynomialMatchingBound`](../OnlineMetricMatching/EveryMetric.lean), [`PaperResults.polynomialMatchingBound`](../OnlineMetricMatching/PaperResults.lean) | [`PathAllocation.polynomialMatchingBound`](../OnlineMetricMatching/PathAllocation/PolynomialTime.lean) |
| [`matchingBound_4_3_explicit`](../OnlineMetricMatching/MatchingBound.lean) and [`RunningTime.polynomialMatchingBound`](../OnlineMetricMatching/RunningTime/PolynomialTime.lean) on finite spaces | Specialize the current statements to a finite space. |

The earlier [guide](https://github.com/abenenson/online-metric-matching/blob/v1.0.0/docs/paper-map.md)
uses the numbering of the [version 1 paper](https://doi.org/10.5281/zenodo.25834945).
Version 1.0.0 [compared the two earlier statements](https://github.com/abenenson/online-metric-matching/blob/v1.0.0/Challenge.lean).

## Comparison over Mathlib

[Challenge.lean](../Challenge.lean) states the current finite-lottery bound
`PathAllocation.matchingBoundExplicit` and real-tape program bound
`PathAllocation.polynomialMatchingBound` using only Mathlib.
[comparator.json](../comparator.json) pairs these statements with the
library proofs. The two proof holes in the comparison target are intentional.
No proof imports it, and the default build excludes it. For the fair-word
guarantee and rational replay, see [Verify.lean](../Verify.lean).

## Reproduction and trust

[The check script](../scripts/check.sh) scans the proof sources and client,
builds the [main import](../OnlineMetricMatching.lean) and
[Verify.lean](../Verify.lean) with warnings treated as errors, then runs
the [inventory audit](../scripts/audit.py). The client checks the axiom
dependencies of all library declarations, including private and generated
ones. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.
The audit compares the source and kernel inventories, checks the example
in the README and checks binder counts and unused arguments in the
[main](../scripts/statements.txt) and [auxiliary](../scripts/auxiliary.txt)
lists. The [supplement](../scripts/supplement.txt) selects additional
declarations for dependency reports.

The logarithmic lower bound is a result from the literature. The [paper](../paper/online-metric-matching.pdf)
uses it to interpret the exponent of the formalized upper bound.

## Checking the exports

We built the project and made all three exports with the pinned Lean
4.36.0 toolchain and lean4export 3.1.0. The two direct attempts to run
all the bundled checkers on 4.36.0 stopped at a host resource limit.
Neither produced a verdict. We ran the additional checks below on saved
exports using tools from Lean 4.37.1.

A replay checks its input file. Compare the SHA-256 digests below to
identify the exact inputs. Times are elapsed seconds for each command,
excluding queue time. Checker times exclude building and exporting.

### Comparing the two statements

The short command `lake comparator` makes its own exports. For the
recorded comparisons we supplied both exports explicitly. The default
Lean kernel and the statement comparison passed with Lake 4.36.0 in
51.44 seconds. With Lake 4.37.1 the statement comparison and all six
kernel checks passed in 157 seconds.

To reproduce these comparisons, use Bash from the repository root with
both toolchains installed through Elan. The two versions of Lake select
the same ordered list of targets for [comparator.json](../comparator.json).

```bash
set -eu
out=$(mktemp -d)
lake build --wfail Challenge OnlineMetricMatching
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  OnlineMetricMatching.PathAllocation.matchingBoundExplicit
  OnlineMetricMatching.PathAllocation.polynomialMatchingBound
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
lake env leanexport Challenge -- "${targets[@]}" > "$out/challenge.jsonl"
lake env leanexport OnlineMetricMatching -- "${targets[@]}" > "$out/solution.jsonl"
sha256sum "$out/challenge.jsonl" "$out/solution.jsonl"
```

| Input | Bytes | Export time (s) | SHA-256 |
| --- | ---: | ---: | --- |
| `challenge.jsonl` | 174,374,037 | 9 | `609bb46b6a6bc552ccffbe24a4c98d15452ca2293f119253b14f8743fd320cdf` |
| `solution.jsonl` | 404,407,058 | 11 | `04397ddb0e9ae55cbe5afbeacb219611d7cc2866daca285de39686fd73668da6` |

The 4.36.0 comparison used files identical to Lake’s own exports.
The table gives the times for the fresh exports used by the 4.37.1
comparison. Both pairs had the digests shown. In the same shell, run
the two comparisons on these files.

```bash
lake comparator --challenge-from-export "$out/challenge.jsonl" \
  --solution-from-export "$out/solution.jsonl"
elan run leanprover/lean4:v4.37.1 lake comparator --paranoid \
  --challenge-from-export "$out/challenge.jsonl" \
  --solution-from-export "$out/solution.jsonl"
```

### Checking the library and verification client

The two default targets bring in all 808 library modules and `Verify`.
The separate comparison target `Challenge` is outside this export.
From the repository root, create the combined export with the project
toolchain.

```bash
set -eu
work=$(mktemp -d)
lake build --wfail
lake env leanexport OnlineMetricMatching Verify > "$work/library.jsonl"
sha256sum "$work/library.jsonl"
```

The export took 72 seconds. The file was 2,615,762,158 bytes with
SHA-256 `5068125fcceaa630ef9ad3fe0bb1db6fd658c641b57ca335dc9d870c1a414355`.

Run each checker separately on this file. The commands below show the
checker invocations for a standard Linux Elan installation. Adjust
`bin` if needed. For the recorded runs we also isolated each process
with `bubblewrap`, with the project hidden and the inputs read-only.

```bash
bin="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.37.1/bin"
cd "$work"
cat > kernel.json <<'EOF'
{
  "use_stdin": false,
  "export_file_path": "library.jsonl",
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": false,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true
}
EOF
"$bin/leanchecker-paranoid" --from-export library.jsonl
"$bin/lean4lean" --import library.jsonl
"$bin/nanoda_bin" kernel.json
"$bin/con-leche" --jobs=4 library.jsonl
"$bin/con-ron" --jobs=4 library.jsonl
"$bin/leanchecker" --from-export library.jsonl
```

All six processes exited with status 0. The table summarizes the
outcomes. The two Lean executables print the same kernel
label. For the recorded nanoda run we also enabled its success message,
leaving the checking settings above unchanged.

| Executable | Result | Time (s) |
| --- | --- | ---: |
| `leanchecker-paranoid` | Accepted | 314 |
| `lean4lean` | Accepted (413,705 declarations checked) | 366 |
| `nanoda_bin` | Accepted (425,140 declarations checked with no typechecking errors) | 58 |
| `con-leche` | Accepted 413,708 declarations | 35 |
| `con-ron` | Accepted 413,708 declarations | 33 |
| `leanchecker` | Accepted | 267 |

The combined export contains Lean’s declaration of `sorryAx`.
[Verify.lean](../Verify.lean) checks separately that no library
declaration depends on it.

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
