module

public import OnlineMetricMatching.PathAllocation.PolynomialTime
public import OnlineMetricMatching.PathAllocation.BitTime

/-!
# Time guarantees for path allocation

`polynomialMatchingBoundExplicit` gives the real-tape and fair-word guarantees
for `ArrayTime.program`. For inputs with bounded rational distances,
`bitProgramBound` controls the histories and `rationalProgramBound` prices their replay.
The finite lottery bounds are `matchingBound` and `matchingBoundExplicit`.
-/
