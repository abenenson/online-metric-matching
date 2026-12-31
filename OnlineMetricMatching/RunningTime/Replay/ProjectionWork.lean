module

public import OnlineMetricMatching.RunningTime.Replay.PermutationWork

/-!
# Counting the off-site projection and distance rows

Each request needs one nearest-copy scan and one row of distances
from the selected copy to all labeled copies. The result agrees with
the projected matrix used for the schedule. Count a distance query as
one real operation, and reserve space for all permutation updates.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Paths Paths.Work
variable {k n : ℕ} {X : Type} [MetricSpace X] (v : Fin k → X) (hk : 1 ≤ k)

def closestWork (y : X) :=
  minimum 1 (fun i ↦ pureCost 2 4 (candidates v y i))

lemma closest_value (y : X) : (closestWork v y).value = scan (candidates v y) := by
  rw [closestWork,minimum_value]
  rfl

lemma closest_steps (y : X) : (closestWork v y).steps ≤ 2 + k*30 :=
  minimum_steps (b := 6) _ _ (fun _ ↦ le_rfl)

def rowWork (y : X) : Run (Option (Fin k × Vector ℝ k)) :=
  thenDo (closestWork v y) fun result ↦
    match result with
    | none => pureCost 0 2 none
    | some e =>
      thenDo (sweep fun j ↦ pureCost 2 3 (dist (v e.data) (v j))) fun d ↦
        pureCost 0 4 (some (e.data,d))

theorem row_spec (y : X) :
    ∃ i d, (rowWork v y).value = some (i,d) ∧ v i = (nearest v hk y).val ∧
      d.get = ordinary (sites v) (nearest v hk y) ∧ (rowWork v y).steps ≤ 10 + 39*k := by
  let e := (scan (candidates v y)).get (found v hk y)
  let f := fun j ↦ dist (v e.data) (v j)
  have he : (closestWork v y).value = some e :=
    (closest_value v y).trans (Option.some_get (found v hk y)).symm
  refine ⟨e.data,Vector.ofFn f,?_,rfl,?_,?_⟩
  · simp only [rowWork,thenDo,he,sweep,pureCost]
    rfl
  · funext j
    simp [Vector.get]
    rfl
  rw [rowWork,then_steps,he]
  apply le_trans (Nat.add_le_add_right (closest_steps v y) _)
  rw [then_steps]
  have ht := sweep_steps (fun j ↦ pureCost 2 3 (dist (v e.data) (v j)))
    (b := 5) (fun _ ↦ le_rfl)
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_right ht 4) _)
  linarith

/-- Total work outside the component rules, including a reserved switch
and output access for each arrival and initialization of the two arrays. -/
def overhead (x : Fin n → X) :=
  (writeMaps (id : Fin k → Fin k) id).steps +
  (∑ i, ((rowWork v (x i)).steps + 32 * (k+1)^2 + 4)) +
  (schedule (sites v) (nearest v hk ∘ x)).steps

theorem overhead_bound (x : Fin n → X) (h : n ≤ k) :
    overhead v hk x ≤ 256 * (k+1)^5 ∧ visits (sites v) (nearest v hk ∘ x) ≤ k^2 := by
  obtain ⟨_,hs,hv⟩ := schedule_correct (sites v) (nearest v hk ∘ x) h
  refine ⟨?_,hv⟩
  have hu : ∑ i, ((rowWork v (x i)).steps + 32 * (k+1)^2 + 4) ≤
      ∑ _i : Fin n, (10 + 39*k + 32 * (k+1)^2 + 4) := by
    refine sum_le_sum fun i _ ↦ ?_
    obtain ⟨_,_,_,_,_,hr⟩ := row_spec v hk (x i)
    omega
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  unfold overhead
  apply (Nat.add_le_add (Nat.add_le_add (write_steps _ _)
    (hu.trans (Nat.mul_le_mul_right _ h))) hs).trans
  have he := Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 3 ≤ 5 by decide)
  linarith [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]

end OnlineMetricMatching.RunningTime.Doubling
