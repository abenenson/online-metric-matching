module

public import OnlineMetricMatching.RunningTime.Paths.EdgeWork

/-!
# One polynomial bound for all relaxation rounds

The loop state consists of a materialized distance table and the best
complete augmentation seen so far. One step reads the old table and writes
a fresh one. The fold charges the initial scan and the new edge scan in
every round. Returning the incumbent needs only its record reference.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Work

variable {n k : ℕ} (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (a : Fin n → Fin k)

abbrev Layer (n k : ℕ) := Table n k × Option (Entry (Output n k))

def firstLayer : Run (Layer n k) :=
  thenDo (sweep (startCopy a)) fun D ↦
    thenDo (finalScan w D) fun best ↦ pureCost 0 6 (D,best)

def nextLayer (prev : Layer n k) : Run (Layer n k) :=
  thenDo (sweep (improve C a prev.1)) fun D ↦
    thenDo (finalScan w D) fun best ↦
      thenDo (compare (n+2) prev.2 best) fun winner ↦ pureCost 0 10 (D,winner)

def rounds : ℕ → Run (Layer n k)
  | 0 => firstLayer w a
  | r+1 => thenDo (rounds r) (nextLayer C w a)

def search : Run (Option (Entry (Output n k))) :=
  thenDo (rounds C w a n) fun p ↦ pureCost 0 2 p.2

lemma rounds_value (r : ℕ) : (rounds C w a r).value = layers C w a r := by
  induction r with
  | zero =>
    simp only [rounds,firstLayer,thenDo,sweep,start_value,final_value,pureCost,layers]
  | succ r ih =>
    simp only [rounds,nextLayer,thenDo,ih,sweep,improve_value,final_value,compare,pureCost,layers]

theorem search_value : (search C w a).value = solve C w a := by
  simp only [search,thenDo,pureCost,rounds_value,solve]

lemma first_steps (hk : n ≤ k) : (firstLayer w a).steps ≤ 100 * (k+1)^3 := by
  rw [firstLayer,then_steps,then_steps]
  apply le_trans (Nat.add_le_add (sweep_steps _ (start_steps a))
    (Nat.add_le_add_right (final_steps w _) _))
  change 2 + k * (16 + 37*n + 4) + (2 + k * (50 + 14*n) + 6) ≤ _
  have h := Nat.mul_le_mul_left k hk
  linarith [Nat.zero_le (k*k*k),Nat.zero_le (k*k),Nat.zero_le k]

lemma next_steps (prev : Layer n k) (hk : n ≤ k) :
    (nextLayer C w a prev).steps ≤ 100 * (k+1)^3 := by
  rw [nextLayer,then_steps,then_steps,then_steps]
  apply le_trans (Nat.add_le_add (sweep_steps _ (improve_steps C a prev.1))
    (Nat.add_le_add_right (final_steps w _) _))
  simp only [compare,pureCost,Run.steps]
  have h := Nat.mul_le_mul_left k hk
  have hh := Nat.mul_le_mul_left k h
  linarith [Nat.zero_le (k*k*k),Nat.zero_le (k*k),Nat.zero_le k]

lemma rounds_steps (r : ℕ) (hk : n ≤ k) :
    (rounds C w a r).steps ≤ (r+1) * (100 * (k+1)^3) := by
  induction r with
  | zero => simpa only [rounds,zero_add,one_mul] using first_steps w a hk
  | succ r ih =>
    rw [rounds,then_steps,add_mul (r+1),one_mul]
    exact Nat.add_le_add ih (next_steps C w a _ hk)

theorem search_steps (hk : n < k) :
    (search C w a).steps ≤ 102 * (k+1)^4 := by
  rw [search,then_steps]
  apply le_trans (Nat.add_le_add_right (rounds_steps C w a n hk.le) _)
  have h := Nat.mul_le_mul_right (100 * (k+1)^3) (show n + 1 ≤ k + 1 by omega)
  change (n+1) * (100 * (k+1)^3) + 2 ≤ _
  linarith [show 1 ≤ (k+1)^4 by exact Nat.one_le_pow 4 _ (by omega)]

theorem search_correct (ho : Optimal C a) (hk : n < k) :
    ∃ e, (search C w a).value = some e ∧ Correct C w a e ∧
      e.data = augment C w a ho hk ∧ (search C w a).steps ≤ 102 * (k+1)^4 := by
  have he := (Option.some_get (solve_some C w a ho hk)).symm
  exact ⟨_,(search_value C w a).trans he,solve_correct C w a ho he,rfl,search_steps C w a hk⟩

end Work

end OnlineMetricMatching.RunningTime.Paths
