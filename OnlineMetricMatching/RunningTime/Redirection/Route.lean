module

public import OnlineMetricMatching.RunningTime.Commands.Arrays
public import OnlineMetricMatching.RunningTime.Policy.FirstDraws

/-!
# Scanning for the highest separating split

For each split j, fetch the guide selected by the request's ordinal at j.
Scan every row of the winning labels for that target. The last mismatch
is stored as one plus its index, reserving zero for agreement everywhere.
A second ascending scan keeps the last eligible destination.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

namespace Route

variable {k T b M i j : ℕ} {p : Ports k T} {s t : State}

structure Data (b : ℕ) where
  height : ℕ
  rank : Fin b → ℕ
  id : ℕ → Fin b → ℕ
  ordinal : ℕ → Fin b → ℕ
  target : ℕ → Fin b
  request : Fin b
  row : ℕ

namespace Data

variable (D : Data b)

def guide (j : ℕ) := D.ordinal j D.request

def destination (j : ℕ) := D.target (D.guide j)

def last (y : Fin b) : ℕ → ℕ
  | 0 => 0
  | i+1 => if D.id i D.request = D.id i y then last y i else i+1

def pass : ℕ → Fin b
  | 0 => D.request
  | j+1 => if D.last (D.destination j) D.height = j+1 then D.destination j else pass j

def result := D.pass D.height

end Data

structure Stored (D : Data b) (M : ℕ) (s : State) : Prop where
  zero : s.nat 4 = 0
  row : s.nat 12 = D.row
  request : s.nat 13 = D.request.val
  height : s.nat 23 = D.height
  width : s.nat 81 = b
  bases : ∀ r, r = 21 ∨ r = 24 ∨ r = 27 ∨ r = 28 → 256 ≤ s.nat r ∧ s.nat r ≤ M
  width_le : b ≤ M
  height_le : D.height ≤ M
  row_le : D.row ≤ M
  rank_le : D.rank D.request ≤ M
  guide_le : ∀ j < D.height, D.guide j ≤ M
  rank : s.nat (s.nat 28 + D.request.val) = D.rank D.request
  ordinal : ∀ j < D.height,
    s.nat (s.nat 27 + D.rank D.request * D.height + j) = D.guide j
  target : ∀ j < D.height, s.nat (s.nat 21 + D.guide j * b + D.row) = (D.destination j).val
  ids : ∀ i < D.height, ∀ y : Fin b, s.nat (s.nat 24 + i*b + y.val) = D.id i y

structure Frame (s t : State) : Prop where
  nat : ∀ r, r ≠ 1 → (r < 14 ∨ 20 < r) → r ≠ 29 → r ≠ 30 → t.nat r = s.nat r
  real : t.real = s.real
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

def skip := op (.copyN 19 19)
def mark := op (.succ 19 16)

def compareIDs :=
  branch (.natLE 17 18) (branch (.natLE 18 17) skip mark) mark

def inspect :=
  readN 17 24 81 16 13 ;; readN 18 24 81 16 15 ;; compareIDs ;; op (.succ 16 16)

def highest := op (.zero 16) ;; op (.zero 19) ;; loop 23 inspect

def fetch :=
  readN 29 28 4 4 13 ;; readN 30 27 23 29 14 ;; readN 15 21 81 30 12

def retain := op (.copyN 20 20)

def update :=
  op (.succ 14 14) ;; branch (.natLE 14 19)
    (branch (.natLE 19 14) (op (.copyN 20 15)) retain) retain

def tryLevel := fetch ;; highest ;; update

def redirect := op (.copyN 20 13) ;; op (.zero 14) ;; loop 23 tryLevel

def accessTime (M : ℕ) := 9 + M * (2 + 2*M) + 4*M
def inspectTime (M : ℕ) := 2 * accessTime M + 7
def highestTime (M : ℕ) := 5 + M + M * inspectTime M
def tryTime (M : ℕ) := 3 * accessTime M + highestTime M + 9
def redirectTime (M : ℕ) := 5 + M + M * tryTime M

end Route

end OnlineMetricMatching.RunningTime.RAM
