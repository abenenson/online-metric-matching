module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Policy

/-!
# Reconcile a replay with the live assignment

The temporary bijection and its inverse occupy slots 76 and 77.
Each historical pair swaps two images in constant many table operations.
Compose with the live bijection, emit the new copy and roll both vectors
forward for the next arrival.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code

namespace Code

def fuse :=
  seq (get 90 73 89) <|
  seq (get 91 72 89) <|
  seq (get 92 77 91) <|
  seq (get 93 76 90) <|
  seq (put 91 76 90) <|
  seq (put 93 76 92) <|
  seq (put 90 77 91) (put 92 77 93)

def reconcile :=
  seq (each 89 2 (seq (put 89 76 89) (put 89 77 89)))
    (branch (.natLE 64 4) nop (each 89 71 fuse))

def composeLive :=
  each 89 2 (seq (get 90 76 89) (seq (get 91 74 90) (put 91 75 89)))

def emit := seq (get 90 73 71) (get 0 75 90)

def roll :=
  seq (each 89 68 (seq (get 90 73 89) (put 90 72 89))) <|
  seq (each 89 2 (seq (get 90 75 89) (put 90 74 89))) (op (.copyN 71 68))

end Code

def switchCmd := seq Code.reconcile <| seq Code.composeLive <| seq Code.emit Code.roll

end OnlineMetricMatching.RunningTime.Doubling
