module

public import OnlineMetricMatching.RunningTime.Commands.Arrays
public import OnlineMetricMatching.RunningTime.PathCommands.ScanPrefix
public import OnlineMetricMatching.RunningTime.Paths.MeasurableGuide

/-!
# Row-major residual path command

Natural 32 is the number of copies, 33 the number of old rows. Pointers
34 through 36 hold the cost matrix, old assignment and recommendation
history in chronological order. Real 32 holds the optimum. The work
tables use two disjoint banks of labels with a real key, a reachability
bit, a fresh copy and a chronological assignment row. The incumbent
survives all cost ties. The caller supplies one new matrix row.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd

namespace Code

def nop := op (.copyN 63 63)
def inc (r : ℕ) := op (.succ r r)
def each (i n : ℕ) (body : Cmd) :=
  seq (op (.zero i)) (loop n (seq body (inc i)))

def get (d base i : ℕ) := readN d base 4 4 i
def put (d base i : ℕ) := writeN d base 4 4 i
def getCost (d base i : ℕ) := readR d base 4 4 i
def putCost (d base i : ℕ) := writeR d base 4 4 i

/-- Copy n assignment indices between rows. Row zero and a vector
share the same addressing rule. -/
def copyRow (src i dst j : ℕ) := each 59 33
  (seq (readN 56 src 32 i 59) (writeN 56 dst 32 j 59))

/-- Copy a label at copy 49. -/
def copyLabel (flags fresh rows destFlags destFresh destRows : ℕ) :=
  seq (get 53 flags 49) <|
  seq (put 53 destFlags 49) <|
  branch (.natLE 53 4) nop <|
  seq (getCost 49 flags 49) <|
  seq (putCost 49 destFlags 49) <|
  seq (get 58 fresh 49) <|
  seq (put 58 destFresh 49) (copyRow rows 49 destRows 49)

/-- Owner 32 is the sentinel. No assigned row has that number. -/
def owners := seq (each 49 32 (put 32 45 49))
  (each 51 33 (seq (get 56 35 51) (put 51 45 56)))

def seed := each 49 32 <|
  seq (get 52 45 49) <|
  branch (.natLE 32 52)
    (seq (put 3 38 49) <| seq (put 49 39 49) <|
      seq (op (.cast 49 4)) <| seq (putCost 49 38 49) (copyRow 35 4 40 49))
    (put 4 38 49)

/-- Replace the tentative label at 49 by the extension through 50.
Register 52 is the chronological index of the row being rerouted. -/
def accept :=
  seq (op (.copyN 54 3)) <|
  seq (op (.copyR 49 50)) <|
  seq (get 58 39 50) <|
  seq (copyRow 40 50 43 49) (writeN 50 43 32 49 52)

def tryEdge :=
  seq (get 53 38 50) <|
  branch (.natLE 53 4) nop <|
  seq (readR 50 34 32 52 50) <|
  seq (op (.sub 50 50 51)) <|
  seq (getCost 52 38 50) <|
  seq (op (.add 50 52 50)) <|
  branch (.natLE 54 4) accept (branch (.realLE 49 50) nop accept)

def relaxCopy :=
  seq (copyLabel 38 39 40 41 42 43) <|
  seq (get 52 45 49) <|
  branch (.natLE 32 52) nop <|
  seq (op (.copyN 54 53)) <|
  seq (readR 51 34 32 52 49) <|
  seq (each 50 32 tryEdge) <|
  seq (put 54 41 49) <|
  branch (.natLE 54 4) nop (seq (putCost 49 41 49) (put 58 42 49))

def save :=
  seq (op (.copyN 55 3)) <|
  seq (op (.copyR 48 50)) <|
  seq (get 37 39 49) <|
  seq (copyRow 40 49 44 4) (put 49 44 33)

def firstEdge := each 49 32 <|
  seq (get 53 38 49) <|
  branch (.natLE 53 4) nop <|
  seq (getCost 49 38 49) <|
  seq (readR 50 34 32 33 49) <|
  seq (op (.add 50 50 49)) <|
  branch (.natLE 55 4) save (branch (.realLE 48 50) nop save)

def round := seq (each 49 32 relaxCopy) <|
  seq (each 49 32 (copyLabel 41 42 43 38 39 40)) firstEdge

def publish :=
  seq (copyRow 44 4 35 4) <|
  seq (get 56 44 33) <|
  seq (put 56 35 33) <|
  seq (put 37 36 33) (op (.add 32 32 48))

end Code

/-- Keeps the input count in 33. The caller advances it after this step. -/
def augmentCmd := seq (seq (seq Code.owners <| seq Code.seed <| seq (op (.zero 55)) Code.firstEdge)
  (loop 33 Code.round)) Code.publish

end OnlineMetricMatching.RunningTime.Paths
