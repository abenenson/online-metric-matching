module

public import OnlineMetricMatching.RunningTime.Policy.Component
public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseTime

/-!
# Polynomial-time online metric matching

The program consists of one preparation and one response command.
The response projects each request, updates the optimal prefix assignment,
resets the budget directly to twice the new optimum when necessary and
replays the component simulations from the cached tape. Both the total
time polynomial and the expected-cost constant are uniform over inputs.
`EveryMetric.polynomialMatchingBound` extends this finite-space proof to
arbitrary metric spaces without changing the program or constants.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.
-/

public section
namespace OnlineMetricMatching.RunningTime

open RAM Doubling

/-- The real RAM program has the stated expected cost and worst-case total time. -/
theorem polynomialMatchingBound : PolynomialMatchingBound :=
  assemble component componentTime (fun k ↦ responseTime k (componentTime k))
    (responseTime_poly component_poly) component_kernel
    (fun k T _ _ ↦ respond_spec k T component (componentTime k))

end OnlineMetricMatching.RunningTime
