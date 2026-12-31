module

public import OnlineMetricMatching.RunningTime.Paths.ScanWork

/-!
# Work to score and materialize residual edges

A candidate reserves two arithmetic operations and four real accesses.
The counted implementation copies the updated path vector explicitly,
including unchanged coordinates, even though a predecessor implementation
could avoid many of those copies. Only one previously built table is read.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Work
variable {n k : ℕ} (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ)
  (a : Fin n → Fin k) (D : Table n k)

def startCopy (s : Fin k) : Run (Option (Label n k)) :=
  thenDo (findOwner a s) fun o ↦
    pureCost 2 (12 + 6*n) (if o.isSome then none else some ⟨0,s,a⟩)

def trial (i : Fin n) (t : Fin k) : Run (Option (Label n k)) :=
  match D.get t with
  | none => pureCost 0 4 none
  | some e =>
    let key := e.key + (C i t - C i (a i))
    thenDo (sweep fun j ↦ pureCost 0 4 (if j = i then t else e.data.2 j)) fun b ↦
      pureCost 6 12 (some ⟨key,e.data.1,b.get⟩)

def improve (s : Fin k) : Run (Option (Label n k)) :=
  thenDo (findOwner a s) fun o ↦ thenDo (pureCost 0 6 ()) fun _ ↦
    match o with
    | none => pureCost 2 (12 + 6*n) (D.get s)
    | some l => thenDo (minimum (n+1) (trial C a D l.data)) fun b ↦
        compare (n+1) (D.get s) b

def finalScan : Run (Option (Entry (Output n k))) :=
  minimum (n+2) fun s ↦ pureCost 6 (14 + 8*n) ((D.get s).map (finish w s))

lemma start_value (s : Fin k) : (startCopy a s).value = initial a s := by
  simp only [startCopy,thenDo,owner_value,pureCost,initial]

lemma trial_value (i : Fin n) (t : Fin k) :
    (trial C a D i t).value = (D.get t).map (advance C a i t) := by
  rw [trial]
  cases D.get t with
  | none => rfl
  | some e =>
    have he : (Vector.ofFn (fun j ↦ if j = i then t else e.data.2 j)).get =
        update e.data.2 i t := by
      funext j
      have hu (f : Fin n → Fin k) : (Vector.ofFn f).get j = f j := by
        simp [Vector.get]
        rfl
      rw [hu]
      by_cases hj : j = i <;> simp [hj]
    simp only [thenDo,sweep,pureCost,he,Option.map_some,advance]

lemma improve_value (s : Fin k) : (improve C a D s).value = relax C a D s := by
  simp only [improve,thenDo,owner_value,relax]
  cases owner a s with
  | none => rfl
  | some l => simp only [minimum_value,trial_value,compare,pureCost,row]

lemma final_value : (finalScan w D).value = lastScan w D := by
  rw [finalScan,minimum_value]
  rfl

lemma start_steps (s : Fin k) : (startCopy a s).steps ≤ 16 + 37*n := by
  rw [startCopy,then_steps]
  simp only [pureCost,Run.steps]
  have h := owner_steps a s
  unfold Run.steps at h
  omega

lemma trial_steps (i : Fin n) (t : Fin k) : (trial C a D i t).steps ≤ 20 + 8*n := by
  rw [trial]
  split
  · simp only [pureCost,Run.steps]
    omega
  next e _ =>
    rw [then_steps]
    have h := sweep_steps (fun j ↦ pureCost 0 4 (if j = i then t else e.data.2 j))
      (b := 4) (fun _ ↦ le_rfl)
    simp only [pureCost,Run.steps] at *
    linarith

lemma improve_steps (s : Fin k) :
    (improve C a D s).steps ≤ 30 + 37*n + k * (44 + 14*n) := by
  rw [improve,then_steps,then_steps]
  apply le_trans (Nat.add_le_add_right (owner_steps a s) _)
  split
  · simp only [pureCost,Run.steps]
    omega
  next l _ =>
    rw [then_steps]
    have h := minimum_steps (n+1) (trial C a D l.data) (trial_steps C a D l.data)
    simp only [compare,pureCost,Run.steps] at *
    linarith

lemma final_steps : (finalScan w D).steps ≤ 2 + k * (50 + 14*n) := by
  unfold finalScan
  apply le_trans (minimum_steps _ _ (b := 20 + 8*n) (fun _ ↦ by
    simp only [Run.steps,pureCost]
    omega))
  exact le_of_eq (by ring)

end Work

end OnlineMetricMatching.RunningTime.Paths
