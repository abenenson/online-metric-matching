module

public import OnlineMetricMatching.RunningTime.Paths.EdgeCount
public import OnlineMetricMatching.RunningTime.Paths.MeasurableGuide
public import OnlineMetricMatching.RunningTime.Replay.ProjectionWork

/-!
# Checks on augmentation and replay

Building the separate library checks the logical dependencies of the
computed recommendations, step counts, projection and replay theorems.
-/

open OnlineMetricMatching.RunningTime

/-- info: 'OnlineMetricMatching.RunningTime.Paths.Path.split_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.Path.split_cycle

/-- info: 'OnlineMetricMatching.RunningTime.Paths.table_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.table_path

/-- info: 'OnlineMetricMatching.RunningTime.Paths.table_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.table_bound

/-- info: 'OnlineMetricMatching.RunningTime.Paths.augment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.augment_spec

/-- info: 'OnlineMetricMatching.RunningTime.Paths.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.solve_correct

/-- info: 'OnlineMetricMatching.RunningTime.Paths.shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.shortest

/-- info: 'OnlineMetricMatching.RunningTime.Paths.guide_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.guide_rule

/-- info: 'OnlineMetricMatching.RunningTime.Paths.guide_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.guide_law

/-- info: 'OnlineMetricMatching.RunningTime.Paths.guide_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.guide_event

/-- info: 'OnlineMetricMatching.RunningTime.Paths.prefixCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.prefixCost_eq

/-- info: 'OnlineMetricMatching.RunningTime.Paths.Work.search_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.Work.search_correct

/-- info: 'OnlineMetricMatching.RunningTime.Paths.Work.prefix_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.Work.prefix_steps

/-- info: 'OnlineMetricMatching.RunningTime.Paths.Work.ordinary_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Paths.Work.ordinary_steps

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.budget_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.budget_update

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.phase_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.phase_sum

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.translate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.translate_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.translate_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.translate_chain

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.mean_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.mean_balance

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.phase_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.phase_reduction

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.zero_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.zero_local

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.policy_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.policy_reduction

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.replay_competitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Doubling.replay_competitive

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.normalized_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.normalized_replay

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.schedule_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.schedule_correct

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.live_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.live_update

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.row_spec

/-- info: 'OnlineMetricMatching.RunningTime.Doubling.overhead_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Doubling.overhead_bound
