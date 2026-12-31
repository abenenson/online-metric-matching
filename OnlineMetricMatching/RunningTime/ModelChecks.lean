module

public import OnlineMetricMatching.RunningTime.PolynomialTime
public import OnlineMetricMatching.RunningTime.Bounds
public import OnlineMetricMatching.RunningTime.ExampleCost

/-!
# Checks on the model

Check the dependencies of the target proposition, the interpreter invariants,
the two-copy test and the uniform time and cost theorem.
-/

open OnlineMetricMatching.RunningTime

/-- info: 'OnlineMetricMatching.RunningTime.PolynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PolynomialMatchingBound

/-- info: 'OnlineMetricMatching.RunningTime.polynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polynomialMatchingBound

/-- info: 'OnlineMetricMatching.RunningTime.Realizes.no_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Realizes.no_reuse

/-- info: 'OnlineMetricMatching.RunningTime.Realizes.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Realizes.unique

/-- info: 'OnlineMetricMatching.RunningTime.Realizes.integer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Realizes.integer_bound

/-- info: 'OnlineMetricMatching.RunningTime.Example.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Example.run_exact

/-- info: 'OnlineMetricMatching.RunningTime.Example.solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Example.solves
