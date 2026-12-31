module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseTime
public import OnlineMetricMatching.RunningTime.ReplayCommands.OrderedLaw

/-!
# Checks on the costed response

Check the logical dependencies of the packed matching update, the
ordered replay on fixed tapes, correspondence with the component
policy and the two polynomial bounds as part of the runtime library.
-/

open OnlineMetricMatching.RunningTime

/-- info: 'OnlineMetricMatching.RunningTime.Paths.augmentCmd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.augmentCmd_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.ordered_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.ordered_bound

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.ObservableComponents.ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Doubling.ObservableComponents.ordered

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.Marginals.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.Marginals.ordered

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.zeroOrder_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.zeroOrder_ordered

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.project_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.project_site

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.switch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.switch_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.components_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.components_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.update_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.transition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.transition_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.Persistent.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.Persistent.init

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.Persistent.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Doubling.Persistent.receive

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.respond_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.respond_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.augmentTime_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.augmentTime_poly

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.responseTime_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.responseTime_poly
