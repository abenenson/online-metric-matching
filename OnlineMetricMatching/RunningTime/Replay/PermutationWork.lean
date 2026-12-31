module

public import OnlineMetricMatching.RunningTime.Replay.Visits

/-!
# Tabulating the free-copy translation

Two arrays store a permutation and its inverse. Splicing a request
into the alternating paths uses the old inverse to locate the other
endpoint. Rebuilding both arrays at every splice gives a conservative
quadratic switch bound without iterating a nested permutation expression.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Paths.Work
variable {k n : ℕ}

abbrev Maps (k : ℕ) := Vector (Fin k) k × Vector (Fin k) k

def arrays (e : Equiv.Perm (Fin k)) : Maps k :=
  (Vector.ofFn e,Vector.ofFn e.symm)

lemma get_array (f : Fin k → Fin k) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

def writeMaps (f g : Fin k → Fin k) : Run (Maps k) :=
  thenDo (sweep (fun s ↦ pureCost 0 12 (f s))) fun F ↦
    thenDo (sweep (fun s ↦ pureCost 0 12 (g s))) fun G ↦ pureCost 0 6 (F,G)

lemma write_steps (f g : Fin k → Fin k) : (writeMaps f g).steps ≤ 10 + 32*k := by
  rw [writeMaps,then_steps,then_steps]
  have hf := sweep_steps (fun s ↦ pureCost 0 12 (f s)) (b := 12) (fun _ ↦ le_rfl)
  have hg := sweep_steps (fun s ↦ pureCost 0 12 (g s)) (b := 12) (fun _ ↦ le_rfl)
  exact (Nat.add_le_add hf (Nat.add_le_add hg (show (pureCost 0 6 _).steps ≤ 6 from le_rfl))).trans
    (by omega)

def patchMaps (M : Maps k) (i j : Fin k) : Run (Maps k) :=
  let t := M.2.get j
  let swap := Equiv.swap i t
  thenDo (pureCost 0 10 ()) fun _ ↦
    writeMaps (fun s ↦ M.1.get (swap s)) (fun s ↦ swap (M.2.get s))

def translateWork : {n : ℕ} → (Fin n → Fin k) → (Fin n → Fin k) → Run (Maps k)
  | 0, _, _ => writeMaps id id
  | _+1, a, b => thenDo (translateWork (Fin.tail a) (Fin.tail b))
      fun M ↦ patchMaps M (a 0) (b 0)

lemma patch_value (e : Equiv.Perm (Fin k)) (i j : Fin k) :
    (patchMaps (arrays e) i j).value = arrays ((Equiv.swap i (e.symm j)).trans e) := by
  simp only [patchMaps,arrays,get_array,thenDo,writeMaps,sweep,pureCost]
  rfl

lemma translate_value (a b : Fin n → Fin k) :
    (translateWork a b).value = arrays (translate a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [translateWork,translate]
    simp only [thenDo,ih,patch_value]

lemma translate_steps (a b : Fin n → Fin k) :
    (translateWork a b).steps ≤ (n+1) * (20 + 32*k) := by
  induction n with
  | zero =>
    rw [translateWork,zero_add,one_mul]
    exact (write_steps _ _).trans (by omega)
  | succ n ih =>
    rw [translateWork,then_steps,patchMaps,then_steps,add_mul (n+1),one_mul]
    apply Nat.add_le_add (ih _ _)
    exact (Nat.add_le_add_left (write_steps _ _) 10).trans (by omega)

def reconcile (a b : Fin n → Fin k) (M : Maps k) : Run (Maps k) :=
  thenDo (translateWork a b) fun T ↦
    writeMaps (fun i ↦ M.1.get (T.1.get i)) (fun i ↦ T.2.get (M.2.get i))

theorem reconcile_spec (a b : Fin n → Fin k) (e : Equiv.Perm (Fin k)) (h : n < k) :
    (reconcile a b (arrays e)).value = arrays ((translate a b).trans e) ∧
      (reconcile a b (arrays e)).steps ≤ 32 * (k+1)^2 := by
  constructor
  · simp only [reconcile,thenDo,translate_value,arrays,get_array,writeMaps,sweep,pureCost]
    rfl
  rw [reconcile,then_steps]
  apply (Nat.add_le_add (translate_steps a b) (write_steps _ _)).trans
  linarith [Nat.mul_le_mul_right (20 + 32*k) (show n+1 ≤ k from h)]

variable {X : Type} [MetricSpace X] {v : Fin k → X}

theorem live_update (p : Simulation v) (x : Fin n → X) (y : X)
    (h : n+1 ≤ Fintype.card (Fin k)) :
    let old := arrays (p.live x (Nat.le_of_succ_le h))
    let a := Fin.tail (p.play (push y x) h)
    let b := p.play x (Nat.le_of_succ_le h)
    let next := if budget v x = budget v (push y x) then pureCost 0 2 old else reconcile a b old
    next.value = arrays (p.live (push y x) h) ∧ next.steps ≤ 32 * (k+1)^2 := by
  simp only [Simulation.live_push,Simulation.bridge]
  split
  · exact ⟨rfl,show 2 ≤ 32 * (k+1)^2 by linarith [Nat.one_le_pow 2 (k+1) (by omega)]⟩
  exact reconcile_spec _ _ _ (by simpa using h)

end OnlineMetricMatching.RunningTime.Doubling
