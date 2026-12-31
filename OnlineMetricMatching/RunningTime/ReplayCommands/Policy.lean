module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Components
public import OnlineMetricMatching.RunningTime.Commands.TapeCache

/-!
# The local policy call

A local label is its rank among the surviving global copy numbers. Both
request and answer vectors use chronological positions. A policy receives
the actual normalized metric, can reuse the saved draws, and must return
an entire consistent prefix. At zero budget the wrapper assigns ranks
in chronological order without calling the policy.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Local
open scoped Classical
variable {k T n : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X}

def slot (k d a j : ℕ) := 256 + (k+1)^d + j*(k+1)^a

structure PolicyFrame (s t : State) : Prop where
  nat : ∀ i, i ≠ 1 → (i < 10 ∨ 30 < i) → (i < 96 ∨ 256 ≤ i) →
    (i < s.nat 88 ∨ s.nat 88 + s.nat 82 ≤ i) → i < s.nat 31 → t.nat i = s.nat i
  real : ∀ i, (i < 10 ∨ 30 < i) → (i < 96 ∨ 256 ≤ i) → i < s.nat 31 → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

variable {b : Budgets v} {c : Part X b.val}

abbrev Numbering (v : Fin k → X) {B : ℝ} (c : Part X B) :=
  Index v c ≃o Fin (Fintype.card (Index v c))

structure PolicyInput (d a : ℕ) (ω : Tape T) (e : Numbering v c)
    (x : Fin n → Point (Fin k) c) (s : State) : Prop extends Ready k d a ω s where
  scratch : s.nat 31 = slot k d a 96
  copies : s.nat 81 = Fintype.card (Index v c)
  rows : s.nat 82 = n
  pointers : ∀ j, j = 85 ∨ j = 87 ∨ j = 88 → s.nat j = slot k d a j
  requests : ∀ r, ∃ i : Index v c, supply v c i = x r ∧
    s.nat (s.nat 85 + r.rev.val) = (e i).val
  metric : ∀ i j : Index v c,
    s.real (s.nat 87 + (e i).val * Fintype.card (Index v c) + (e j).val) =
      dist (supply v c i) (supply v c j) / (b.val / k)

def PolicySpec (p : Ports k T) (policy : Cmd) (f : Family v) (d a B : ℕ) : Prop :=
  ∀ (b : Budgets v), 0 < b.val → ∀ (c : Part X b.val) (e : Numbering v c),
    0 < Fintype.card (Index v c) → ∀ {n : ℕ} (x : Fin n → Point (Fin k) c)
      (hn : n ≤ Fintype.card (Index v c)) (s : State), PolicyInput d a p.tape e x s →
    Exec p policy s B (fun t ↦ PolicyFrame s t ∧
      ∀ r, t.nat (s.nat 88 + r.rev.val) = (e ((f b c).run x hn r)).val)

def ZeroOrder (f : Family v) : Prop :=
  ∀ (b : Budgets v), b.val = 0 → ∀ (c : Part X b.val) (e : Numbering v c)
    {n : ℕ} (x : Fin n → Point (Fin k) c) (hn : n ≤ Fintype.card (Index v c)) (r : Fin n),
    (e ((f b c).run x hn r)).val = r.rev.val

end OnlineMetricMatching.RunningTime.Doubling
