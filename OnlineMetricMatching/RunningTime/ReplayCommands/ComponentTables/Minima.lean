module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Gather

/-!
# Least copy in each affordable component

A synchronous round propagates the minimum over affordable neighbors.
Every recorded number stays inside its component. A simple path in
the site graph uses fewer than k edges, leaving a final step even
when its destination has several coincident copies.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Local
open scoped Classical
variable {X : Type} [MetricSpace X] {v : Fin k → X} {H : ℝ}

def across (v : Fin k → X) (H : ℝ) (r : Fin k → Fin k) (i : Fin k) : ℕ → Fin k
  | 0 => r i
  | m+1 => if h : m < k then
      if dist (v i) (v ⟨m,h⟩) ≤ H then min (across v H r i m) (r ⟨m,h⟩)
      else across v H r i m
    else across v H r i m

def spread (v : Fin k → X) (H : ℝ) : ℕ → Fin k → Fin k
  | 0 => id
  | z+1 => fun i ↦ across v H (spread v H z) i k

lemma across_in {r : Fin k → Fin k} (hr : ∀ i, label H (v (r i)) = label H (v i))
    (i : Fin k) (m : ℕ) : label H (v (across v H r i m)) = label H (v i) := by
  induction m with
  | zero => exact hr i
  | succ m ih =>
    rw [across]
    split
    · rename_i hm
      split
      · rename_i hd
        rcases min_choice (across v H r i m) (r ⟨m,hm⟩) with h|h
        · rw [h,ih]
        rw [h,hr]
        by_cases he : v i = v ⟨m,hm⟩
        · rw [he]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := graph X H) ⟨he,hd⟩).symm
      exact ih
    exact ih

lemma spread_in (v : Fin k → X) (H : ℝ) (m : ℕ) (i : Fin k) :
    label H (v (spread v H m i)) = label H (v i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => exact across_in ih i k

lemma across_le (r : Fin k → Fin k) (i j : Fin k) (hd : dist (v i) (v j) ≤ H)
    (m : ℕ) (hm : j.val < m) : across v H r i m ≤ r j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [across]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with he|he
    · subst m
      rw [dite_eq_left j.isLt,ite_eq_left hd]
      exact min_le_right _ _
    split
    · split
      · exact (min_le_left _ _).trans (ih he)
      exact ih he
    exact ih he

lemma spread_edge (i j : Fin k) (hd : dist (v i) (v j) ≤ H) (m : ℕ) :
    spread v H (m+1) i ≤ spread v H m j := across_le _ _ _ hd _ j.isLt

lemma spread_self (v : Fin k → X) (hH : 0 ≤ H) (i : Fin k) (m : ℕ) :
    spread v H m i ≤ i := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (spread_edge i i (by simpa using hH) m).trans ih

lemma spread_walk (hv : Surjective v) (hH : 0 ≤ H) {x y : X} (p : (graph X H).Walk x y)
    (i j : Fin k) (hi : v i = x) (hj : v j = y) (m : ℕ) (hm : p.length < m) :
    spread v H m i ≤ j := by
  induction p generalizing m i with
  | nil =>
    cases m with
    | zero => omega
    | succ m =>
      exact (spread_edge i j (by rw [hi,hj,dist_self]; exact hH) m).trans (spread_self v hH j m)
  | @cons x y z edge path ih =>
    obtain ⟨l,hl⟩ := hv y
    cases m with
    | zero => omega
    | succ m =>
      rw [SimpleGraph.Walk.length_cons] at hm
      exact (spread_edge i l (by rw [hi,hl]; exact edge.2) m).trans
        (ih l hl hj m (by omega))

def root (v : Fin k → X) (H : ℝ) := spread v H k

lemma root_le [Finite X] (hv : Surjective v) (hH : 0 ≤ H) (i j : Fin k)
    (he : label H (v i) = label H (v j)) : root v H i ≤ j := by
  let _ := Fintype.ofFinite X
  have hc : Fintype.card X ≤ k := by simpa using Fintype.card_le_of_surjective v hv
  apply (SimpleGraph.ConnectedComponent.exact he).elim_path
  intro p
  exact spread_walk hv hH p.val i j rfl rfl k (p.property.length_lt.trans_le hc)

lemma root_in (v : Fin k → X) (H : ℝ) (i : Fin k) :
    label H (v (root v H i)) = label H (v i) := spread_in _ _ _ _

lemma root_eq [Finite X] (hv : Surjective v) (hH : 0 ≤ H) (i j : Fin k) :
    root v H i = root v H j ↔ label H (v i) = label H (v j) := by
  constructor
  · intro e
    rw [← root_in v H i,e,root_in]
  intro he
  exact le_antisymm (root_le hv hH _ _ (he.trans (root_in v H j).symm))
    (root_le hv hH _ _ (he.symm.trans (root_in v H i).symm))

end OnlineMetricMatching.RunningTime.Doubling
