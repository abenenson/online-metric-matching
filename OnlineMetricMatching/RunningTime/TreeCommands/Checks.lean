module

public import OnlineMetricMatching.RunningTime.TreeCommands.Physical

/-!
# Logical dependencies of the private tree

Check the interpreter contracts and clocks, the physical layout,
and the transport to the costed hierarchy.
-/

open OnlineMetricMatching.RunningTime.RAM.TreeCommands

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.init_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms init_spec

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.serve_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms serve_spec

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.private_clock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms private_clock

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.hierarchy_ae'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hierarchy_ae

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.ranked_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ranked_eq

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.physical_batch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms physical_batch

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.history_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history_spec

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.history_clock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history_clock

/--
info: 'OnlineMetricMatching.RunningTime.RAM.TreeCommands.Preserves.policyFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Preserves.policyFrame
