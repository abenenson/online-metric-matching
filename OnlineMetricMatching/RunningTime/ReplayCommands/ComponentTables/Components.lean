module

public import OnlineMetricMatching.RunningTime.PathCommands.Augment
public import OnlineMetricMatching.RunningTime.ReplayCommands.Nearest

/-!
# Component labels and chronological policy buffers

Use synchronous minimum propagation through affordable site edges.
For each least representative, scan global copies and projected requests
in increasing order. Compact the two lists separately. The local metric
is floored and scaled using the global supply size. The zero branch
takes consecutive copies at the same point without a division.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code

namespace Code

/-- Slots 78 and 79 are consecutive generations of component labels. -/
def neighbor :=
  seq (readR 90 70 2 89 90) <|
  branch (.realLE 90 64)
    (seq (get 92 78 90) (branch (.natLE 92 91) (op (.copyN 91 92)) nop)) nop

def propagate :=
  seq (each 89 2 (seq (get 91 78 89) (seq (each 90 2 neighbor) (put 91 79 89))))
    (each 89 2 (seq (get 90 79 89) (put 90 78 89)))

def labelCopies := seq (each 89 2 (put 89 78 89)) (loop 2 propagate)

def equal (i j : ℕ) (body : Cmd) :=
  branch (.natLE i j) (branch (.natLE j i) body nop) nop

/-- Store local-to-global in 83 and global-to-local in 84. -/
def localCopies :=
  seq (op (.zero 81)) <|
  each 89 2 <|
  seq (get 90 78 89) <|
  equal 90 80 (seq (put 89 83 81) (seq (put 81 84 89) (inc 81)))

/-- Store requests in local labels, and their chronological global positions. -/
def localRequests :=
  seq (op (.zero 82)) <|
  each 89 68 <|
  seq (get 91 69 89) <|
  seq (get 90 78 91) <|
  equal 90 80 <|
  seq (get 92 84 91) (seq (put 92 85 82) (seq (put 89 86 82) (inc 82)))

def scaleEntry :=
  seq (get 92 83 90) <|
  seq (readR 91 70 2 91 92) <|
  seq (branch (.realLE 91 95) nop
    (branch (.realLE 91 93) (op (.copyR 91 94)) (op (.mul 91 91 92))))
    (writeR 91 87 81 89 90)

/-- Real 93 holds H/k, 92 the reciprocal, 94 one and 95 zero. -/
def scaleMatrix :=
  seq (op (.cast 94 3)) <|
  seq (op (.cast 92 2)) <|
  seq (op (.div 93 64 92)) <|
  seq (op (.div 92 92 64)) <|
  each 89 81 (seq (get 91 83 89) (each 90 81 scaleEntry))

def scatter :=
  each 89 82 <|
  seq (get 90 88 89) <|
  seq (get 91 83 90) <|
  seq (get 92 86 89) (put 91 73 92)

def serveComponent (policy : Cmd) :=
  seq localCopies <|
  seq localRequests <|
  seq (op (.cast 95 4)) <|
  seq (branch (.realLE 64 95) (each 89 82 (put 89 88 89))
    (seq scaleMatrix policy)) scatter

def visitComponent (policy : Cmd) :=
  seq (get 89 78 80) (equal 89 80 (serveComponent policy))

end Code

def componentsCmd (policy : Cmd) :=
  seq Code.labelCopies (each 80 2 (Code.visitComponent policy))

end OnlineMetricMatching.RunningTime.Doubling
