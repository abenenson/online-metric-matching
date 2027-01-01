module

public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPacket
public import OnlineMetricMatching.PathAllocation.ArrayTime
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitDriverAudit
public import OnlineMetricMatching.PathAllocation.RationalBound

/-!
# Rational execution of the array program

The solver and marker share a polynomial height bound for table writes.
The clearing depth is the one used by `ArrayTime.program`, including room for
the final label repair. Pricing the resulting histories preserves the program,
the fair words and the tick bound.
-/

public section
namespace OnlineMetricMatching.PathAllocation

/-- On inputs satisfying `FitsInput`, every fair word has a bounded history
for the same driver that gives the real-tape guarantee. -/
theorem bitProgramBound : BitProgramBound :=
  ArrayPolicy.bitProgramBound_clean (d := ArrayTime.depth) ArrayTime.large
    ArrayTime.budget_poly ArrayTableBound.A_poly ArrayCleanPacket.goodChecks
    ArrayCleanPacket.regular ArrayTime.depth_spec

/-- Rational replay returns the same labels and final state after embedding,
with a polynomial bill under the fixed tick price. -/
theorem rationalProgramBound : RationalProgramBound :=
  BitProgramBound.rationalProgramBound bitProgramBound

end OnlineMetricMatching.PathAllocation
