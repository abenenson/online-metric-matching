module

public import OnlineMetricMatching.RunningTime.UniformCoins.TreeSlots

/-!
# Occupied copies on an actual uniform tape

Each parent completes the union of child traces with the price order
drawn at its own split. The finite table of comparisons determines the
entire trace, even for histories longer than the node's capacity.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace PrivateTree
open OnlineMetricMatching.Tree
variable {X S : Type} [Fintype X] [Fintype S] {T n : ℕ}
  {H : Hierarchy X} {v : S → X} {j l : ℕ} {u : Finset X}

def complete {I : Type} [Fintype I] {w : I → Finset X}
    (hs : Split u w) (q : ∀ i, Process v (w i)) (p : S → ℝ) : Process v u :=
  ⟨_,(hs.partial_merge q).full p⟩

omit [Fintype X] in
lemma complete_eq {I : Type} [Fintype I] {w : I → Finset X}
    (hs : Split u w) (q : ∀ i, Process v (w i)) {p r : S → ℝ} (h : code p = code r) :
    complete hs q p = complete hs q r := by
  apply Subtype.ext
  funext n x
  exact same_chosen ((hs.partial_merge q).task x) h

variable (e : Slots H T) (v : S → X)

def occupy (ω : Tape T) : ∀ l, l ≤ H.J + 1 → ∀ u, H.Node l u → Process v u
  | 0, _, u, _ => ⟨_,(empty_partial v u).full (fun _ ↦ 0)⟩
  | j+1, hl, u, hu =>
    complete (H.split (Nat.le_of_succ_le_succ hl) hu)
      (fun i ↦ occupy ω j (Nat.le_of_succ_le hl) (H.children j u i) (child_node H i))
      (prices e v (Nat.le_of_succ_le_succ hl) hu ω)

lemma occupy_eq (hl : l ≤ H.J+1) (hu : H.Node l u) (ω z : Tape T)
    (he : ∀ i : Fin (H.J+1), i.val < l → ∀ w, codes e v ω i w = codes e v z i w) :
    occupy e v ω l hl u hu = occupy e v z l hl u hu := by
  induction l generalizing u with
  | zero => rfl
  | succ j ih =>
    have hc := he ⟨j,hl⟩ (Nat.lt_succ_self _) u
    simp only [codes,dite_eq_left hu] at hc
    rw [occupy,occupy,complete_eq _ _ hc]
    congr 1
    funext i
    exact ih _ _ fun a ha ↦ he a (Nat.lt_succ_of_lt ha)

lemma occupy_splice (hl : l ≤ H.J+1) (hu : H.Node l u) (ω z : Tape T) :
    occupy e v (splice (layer e l) ω z) l hl u hu = occupy e v ω l hl u hu := by
  apply occupy_eq
  intro i hi w
  unfold codes
  split_ifs with hw
  · rw [prices_other e v _ hw ω z hi]
  rfl

theorem integrable_occupy (hl : l ≤ H.J+1) (hu : H.Node l u) (f : Process v u → ℝ) :
    Integrable (fun ω ↦ f (occupy e v ω l hl u hu)) (tapeLaw T) := by
  apply finite_observable _ (codes_meas e v)
  intro ω z he
  exact congrArg f (occupy_eq e v hl hu ω z fun i _ w ↦ congrFun (congrFun he i) w)

end PrivateTree

end OnlineMetricMatching.RunningTime
