module

public import OnlineMetricMatching.MatchingBound
public import OnlineMetricMatching.RunningTime
public import OnlineMetricMatching.PaperResults
public import OnlineMetricMatching.EveryMetric

/-!
# Online metric matching

Start with `OnlineMetricMatching.EveryMetric` for the two guarantees on
arbitrary metric spaces. `EveryMetric.polynomialMatchingBound` gives one
real RAM program with a worst-case time bound on every tape and an expected
cost bound for each fixed history. `EveryMetric.matchingBound` gives a finite
lottery for each placement with the same powers in the cost bound.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.

See `OnlineMetricMatching.PaperResults` for the results in paper order and
`OnlineMetricMatching.RunningTime` for the guide to the program and its proof.
The finite-space estimates are in `OnlineMetricMatching.MatchingBound` and
`OnlineMetricMatching.RunningTime.PolynomialTime`.
-/
