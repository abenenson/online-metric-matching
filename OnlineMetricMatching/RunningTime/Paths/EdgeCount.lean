module

public import OnlineMetricMatching.RunningTime.PathOperations

/-!
# Minimum edge count among cheapest augmentations

The new row contributes one forward edge. Each changed old row
contributes its reverse edge and one forward edge. The step identity
identifies this count with the actual simple path length. Tie comparison
holds even against competing injections containing disjoint cycles.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

def edges (a b : Fin n → Fin k) := 2 * (changed a b).card + 1

lemma edges_stop (a : Fin n → Fin k) : edges a a = 1 := by simp [edges,changed]

lemma edges_step (ha : Injective a) (hp : Path a f s b) (hi : b i = a i) :
    edges a (update b i s) = edges a b + 2 := by
  have hs : s ≠ a i := fun he ↦ (hp.legal ha).2.1 (mem_used.mpr ⟨i,hi.trans he.symm⟩)
  have he : changed a (update b i s) = insert i (changed a b) := by
    ext j
    by_cases h : j = i
    · simp [changed,h,hs]
    simp [changed,h]
  rw [edges,edges,he,card_insert_of_notMem (by simp [changed,hi])]
  omega

theorem shortest (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (a : Fin n → Fin k)
    (ho : Optimal C a) (hk : n < k) :
    let q := augment C w a ho hk
    edges a (Fin.tail q.best) ≤ 2*k ∧
    ∀ b, Injective b → score (push w C) b = score (push w C) q.best →
      edges a (Fin.tail q.best) ≤ edges a (Fin.tail b) := by
  have he := (Option.some_get (solve_some C w a ho hk)).symm
  let q := augment C w a ho hk
  have hl : (changed a (Fin.tail q.best)).card ≤ n := by
    simpa using card_le_univ (changed a (Fin.tail q.best))
  constructor
  · change edges a (Fin.tail q.best) ≤ _
    unfold edges
    omega
  intro b hb hv
  have ht : (changed a (Fin.tail q.best)).card ≤ (changed a (Fin.tail b)).card :=
    fewest_changes C w a ho he b hb hv
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _

end OnlineMetricMatching.RunningTime.Paths
