module

public import OnlineMetricMatching.RunningTime.Paths.OrderedScan

/-!
# Loop invariants for stable left-to-right minima

The command visits labels in increasing order. The proof-level scan
associates comparisons in the opposite direction. Associativity with
stable ties identifies the left fold at loop exit with that scan.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {α : Type} {k : ℕ}

lemma prefer_assoc (x y z : Option (Entry α)) :
    prefer (prefer x y) z = prefer x (prefer y z) := by
  cases x <;> cases y <;> cases z <;> simp only [prefer]
  all_goals split_ifs <;> simp_all
  · intro; linarith
  split_ifs <;> first | rfl | linarith

lemma prefer_empty (x : Option (Entry α)) : prefer x none = x := by cases x <;> rfl

def partialScan (f : Fin k → Option (Entry α)) : ℕ → Option (Entry α)
  | 0 => none
  | i+1 => if h : i < k then prefer (partialScan f i) (f ⟨i,h⟩) else partialScan f i

lemma partial_succ (f : Fin k → Option (Entry α)) {i : ℕ} (h : i < k) :
    partialScan f (i+1) = prefer (partialScan f i) (f ⟨i,h⟩) := by
  rw [partialScan,dite_eq_left h]

lemma partial_tail (f : Fin (k+1) → Option (Entry α)) (i : ℕ) (h : i ≤ k) :
    partialScan f (i+1) = prefer (f 0) (partialScan (Fin.tail f) i) := by
  induction i with
  | zero => rw [partial_succ _ (by omega),partialScan,partialScan,prefer_empty]; rfl
  | succ i ih =>
    rw [partial_succ f (by omega),ih (by omega),partial_succ _ h,prefer_assoc]
    rfl

theorem partial_full (f : Fin k → Option (Entry α)) : partialScan f k = scan f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partial_tail f k le_rfl,ih,scan]

end OnlineMetricMatching.RunningTime.Paths
