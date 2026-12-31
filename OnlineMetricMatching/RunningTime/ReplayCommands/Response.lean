module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Switch
public import OnlineMetricMatching.RunningTime.ReplayCommands.ZeroOrder
public import OnlineMetricMatching.RunningTime.PathOperations
public import OnlineMetricMatching.RunningTime.Commands.HeapAccess

/-!
# One complete response

The persistent data are the projected history, chronological cost
rows and optimal matching, the current threshold, the replayed answers
and the live permutation. Per-arrival scratch registers have no entry
conditions. Projection consumes the request quota once.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {X : Type} [MetricSpace X]

def appendCmd :=
  seq (put 67 69 33) <| each 89 2 <|
    seq (readR 90 70 2 67 89) (writeR 90 34 32 33 89)

def updateCmd := seq appendCmd <| seq Paths.augmentCmd <| seq (inc 33) <| seq (inc 68) resetCmd

def respondCmd (policy : Cmd) :=
  seq projectCmd <| seq updateCmd (seq (componentsCmd policy) switchCmd)

def uses (j : ℕ) : Prop :=
  34 ≤ j ∧ j ≤ 36 ∨ 38 ≤ j ∧ j ≤ 45 ∨ 69 ≤ j ∧ j ≤ 70 ∨
  72 ≤ j ∧ j ≤ 79 ∨ 83 ≤ j ∧ j ≤ 88

def blocks (k d a : ℕ) (s : State) : Layout where
  base := slot k d a
  active := uses
  width := (k+1)^a
  cap := slot k d a 96
  start := by intros; unfold slot; omega
  stop := by
    intro j hj
    unfold uses at hj
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  apart := by
    intro i j _ _ h
    have hm (m n : ℕ) (he : m < n) : slot k d a m + (k+1)^a ≤ slot k d a n := by
      unfold slot
      rw [Nat.add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    exact (lt_or_gt_of_ne h).imp (hm i j) (hm j i)
  keep i := 256 ≤ i ∧ i < 256 + (k+1)^d
  high _ hi := hi.1
  outside := by intros; left; unfold slot; omega
  initial := s

structure Persistent (v : Fin k → X) (hk : 1 ≤ k) (f : Family (sites v)) (d a : ℕ)
    (ω : Tape T) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) (s : State) : Prop
    extends Ready k d a ω s where
  scratch : s.nat 31 = slot k d a 96
  copies : s.nat 32 = k
  rows : s.nat 33 = n
  length : s.nat 68 = n
  prior : s.nat 71 = n
  pointers : ∀ j, uses j → s.nat j = slot k d a j
  metric : ∀ i j : Fin k, s.real (slot k d a 70 + i.val*k+j.val) = dist (v i) (v j)
  labels : ∀ r : Fin n, ∃ i : Fin k, s.nat (slot k d a 69 + r.rev.val) = i.val ∧
    sites v i = nearest v hk (x r)
  costs : ∀ (r : Fin n) (j : Fin k), s.real (slot k d a 34 + r.rev.val*k+j.val) =
    dist (nearest v hk (x r)).val (v j)
  best : ∀ r : Fin n, s.nat (slot k d a 35 + r.rev.val) =
    ((Paths.optimize (Paths.ordinary (sites v) ∘ (nearest v hk ∘ x)) (by simpa using hn)).best r).val
  run : ∀ r : Fin n, s.nat (slot k d a 36 + r.rev.val) =
    ((Paths.optimize (Paths.ordinary (sites v) ∘ (nearest v hk ∘ x)) (by simpa using hn)).run r).val
  amount : s.real 32 = opt (sites v) (nearest v hk ∘ x)
  budget_eq : s.real 64 = budget (sites v) (nearest v hk ∘ x)
  answers : ∀ r : Fin n, s.nat (slot k d a 72 + r.rev.val) =
    ((replay (ordered f)).play (nearest v hk ∘ x) hn r).val
  live : ∀ i : Fin k, s.nat (slot k d a 74 + i.val) =
    ((replay (ordered f)).live (nearest v hk ∘ x) hn i).val

lemma Persistent.tick {v : Fin k → X} {hk : 1 ≤ k} {f : Family (sites v)} {d a : ℕ}
    {ω : Tape T} {x : Fin n → X} {hn : n ≤ Fintype.card (Fin k)} {s : State}
    (h : Persistent v hk f d a ω x hn s) : Persistent v hk f d a ω x hn s.tick :=
  ⟨⟨h.size,h.one,h.zero,h.base,h.free,h.len,h.width,h.stride,h.draws,h.cache⟩,
    h.scratch,h.copies,h.rows,h.length,h.prior,h.pointers,h.metric,h.labels,h.costs,
    h.best,h.run,h.amount,h.budget_eq,h.answers,h.live⟩

end OnlineMetricMatching.RunningTime.Doubling
