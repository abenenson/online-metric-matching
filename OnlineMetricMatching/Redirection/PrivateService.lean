module

public import OnlineMetricMatching.Redirection.HighestSplit

/-!
# Tree service after redirection

Each guide sees the original prefix. Redirected requests form a consistent
online sequence, served by a fresh tree lottery. The reference injection
at each node bounds the tree bill, and the motion pays the remaining cost.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable [Fintype S] {b : ℕ} (s : S → X) (p : ℕ → Rule X S)

def targets (u : Fin b → X) (hb : b ≤ Fintype.card S) (i : Fin b) (r : ℕ) :=
  s ((p r).run u hb i)

def transform (k : ℕ) (w : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (u : Fin b → X)
    (hb : b ≤ Fintype.card S) := fun i ↦ move k w σ N z (targets s p u hb i) (u i)

lemma past (k : ℕ) (w : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (u : Fin b → X) (y : X)
    (h : b+1 ≤ Fintype.card S) :
    Fin.tail (transform s p k w σ N z (push y u) h) =
      transform s p k w σ N z u (Nat.le_of_succ_le h) := by
  funext i
  apply congrArg (fun t ↦ move k w σ N z t (u i))
  funext r
  exact congrArg s (congrFun ((p r).past u y h) i)

def serve (k : ℕ) (w : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (a : Rule X S) : Rule X S where
  run u hb := a.run (transform s p k w σ N z u hb) hb
  legal _ _ := a.legal _ _
  past u y h := by
    have ht := a.past (Fin.tail (transform s p k w σ N z (push y u) h))
      (transform s p k w σ N z (push y u) h 0) h
    rw [push, Fin.cons_self_tail, past] at ht
    exact ht

variable {w : ℝ}

def play (g : Geometry k w σ N z) : Algorithm X S :=
  ((tree g).tree_rule s (by norm_num) (diameters g)).choose.map (serve s p k w σ N z)

def guideFactor (k : ℕ) := 8 + 64 * pathLoss k

lemma step (hk : Space k X) (g : Geometry k w σ N z) (x : X) (t : ℕ → X) :
    let v := move k w σ N z t x
    dist x v + 4 * 8 * (∑ l ∈ levels k, error (tree g) (ordinal k w σ) t v l) ≤
      guideFactor k * total k w σ N z t x := by
  obtain ⟨hd,hb⟩ := selected hk g t x
  have ht : (∑ l ∈ levels k, original g t x l) ≤
      pathLoss k * total k w σ N z t x := by
    unfold original total
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun r _ ↦ above_sum g hk ..
  dsimp only
  unfold guideFactor
  linarith

variable (u : Fin b → X) (hb : b ≤ Fintype.card S)

theorem play_bound (hk : Space k X) (g : Geometry k w σ N z) :
    expected s (play s p g) u hb ≤
      ∑ i, guideFactor k * total k w σ N z (targets s p u hb i) (u i) := by
  let v := transform s p k w σ N z u hb
  let T := (tree g).tree_rule s (by norm_num) (diameters g)
  have hr : ∀ r, Injective ((p r).run u hb) := fun _ ↦ Rule.legal ..
  change T.choose.mean (fun d ↦ cost s u ((serve s p k w σ N z d).run u hb)) ≤ _
  apply le_trans (b := T.choose.mean (fun d ↦ (∑ i, dist (u i) (v i)) + cost s v (d.run v hb)))
  · apply Lottery.mono
    intro d
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ dist_triangle _ (v i) _
  rw [Lottery.add,Lottery.const]
  have ht := T.choose_spec v hb
  apply le_trans (add_le_add le_rfl (ht.trans (mul_le_mul_of_nonneg_left
    (reference_bound (tree g) (ordinal k w σ) s v _ hr
      (fun j hj x y h ↦ g.shared j hj x y ((together_iff g).mpr h))) (by norm_num))))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  exact step hk g (u i) (targets s p u hb i)

end OnlineMetricMatching.SegmentGuides.Online
