module

public import OnlineMetricMatching.PathAllocation.Hierarchy.RawBall
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.Log

/-! The hierarchy keeps every level, even if the partition does not change.
The cell at a level is named by the entire coarser suffix of raw centers. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace OnlineMetricMatching.PathAllocation

def topLevel (k : ℕ) := Nat.clog 4 (2*k^2)

theorem topLevel_bounds {k : ℕ} (hk : 0 < k) :
    2*k^2 ≤ 4^topLevel k ∧ 4^topLevel k ≤ 8*k^2 := by
  have hp : 1 < 2*k^2 := by
    have : 0 < k^2 := by positivity
    omega
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have h := Nat.pow_pred_clog_lt_self 4 hp
  have h' := Nat.clog_pos (b := 4) (by decide) hp
  unfold topLevel
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos h', pow_succ]
  omega

theorem geometric_length (n : ℕ) :
    ∑ i ∈ range (n+1), (4 : ℝ)^i ≤ 4/3 * 4^n := by
  rw [geom_sum_eq (by norm_num), pow_succ]
  linarith

namespace SiteMetric
variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (D : SiteMetric X)

/-- Pad the suffix at its first entry, so cell names at all levels have the same type. -/
def refined (ω : Tape X N) (i : Fin N) (x : X) (j : Fin N) := D.raw ω (max i j) x

omit [DecidableEq X] in
theorem refined_eq_iff (ω : Tape X N) (i : Fin N) (x y : X) :
    D.refined ω i x = D.refined ω i y ↔ ∀ j, i ≤ j → D.raw ω j x = D.raw ω j y := by
  constructor
  · intro h j hj
    simpa [refined, max_eq_right hj] using congrFun h j
  · intro h
    exact funext fun j => h _ (le_max_left i j)

omit [DecidableEq X] in
theorem nested (ω : Tape X N) {i j : Fin N} (hij : i ≤ j) {x y : X}
    (h : D.refined ω i x = D.refined ω i y) : D.refined ω j x = D.refined ω j y :=
  (D.refined_eq_iff ω j x y).mpr fun l hl => (D.refined_eq_iff ω i x y).mp h l (hij.trans hl)

omit [DecidableEq X] in
theorem raw_zero (ω : Tape X (N+1)) (x : X) : D.raw ω 0 x = x := by
  apply Eq.symm
  apply D.sep
  exact Nat.eq_zero_of_le_zero (D.center_mem 0 (ω 0).2 x)

omit [DecidableEq X] in
theorem singleton_level (ω : Tape X (N+1)) (x y : X) :
    D.refined ω 0 x = D.refined ω 0 y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simpa [D.raw_zero] using (D.refined_eq_iff ω 0 x y).mp h 0 le_rfl

omit [DecidableEq X] in
theorem cell_diameter (ω : Tape X N) (i : Fin N) {x y : X}
    (he : D.refined ω i x = D.refined ω i y) : D.dist x y ≤ 4^i.val := by
  have h := (D.refined_eq_iff ω i x y).mp he i le_rfl
  have hm (z : X) : D.dist z (D.raw ω i z) ≤ radius (ω i) := D.center_mem _ _ _
  have ht := D.triangle x (D.raw ω i x) y
  rw [D.symm (D.raw ω i x) y, h] at ht
  have hx := hm x
  rw [h] at hx
  refine ht.trans ((Nat.add_le_add hx (hm y)).trans ?_)
  unfold radius
  split
  · simp
  · rename_i hi
    have hpow : (4 : ℕ)^i.val = 4^(i.val-1)*4 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have := (ω i).1.isLt
    omega

def edgeCost (ω : Tape X N) (i : Fin N) (x y : X) : ℝ :=
  if D.refined ω i x = D.refined ω i y then 0 else 4^i.val

def treeDist (ω : Tape X N) (x y : X) : ℝ := 2 * ∑ i, D.edgeCost ω i x y

theorem edge_nonneg (ω : Tape X N) (i : Fin N) (x y : X) : 0 ≤ D.edgeCost ω i x y := by
  unfold edgeCost
  split <;> positivity

/-- The top cells all have the common root as parent. -/
theorem dominates (ω : Tape X (N+1)) (x y : X) (hdiam : D.dist x y ≤ 4^N) :
    (D.dist x y : ℝ) ≤ 2 * D.treeDist ω x y := by
  unfold treeDist
  by_cases hxy : x = y
  · simp [hxy, D.refl, edgeCost]
  let S := univ.filter fun i => D.refined ω i x ≠ D.refined ω i y
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, mt (D.singleton_level ω x y).mp hxy⟩⟩
  let i := S.max' hs
  have hd : D.dist x y ≤ 4^i.val*4 := by
    by_cases h : i.val = N
    · rw [h]; omega
    let j : Fin (N+1) := ⟨i.val+1, by omega⟩
    have he : D.refined ω j x = D.refined ω j y := by
      by_contra hn
      have hj : j ≤ i := le_max' S j (mem_filter.mpr ⟨mem_univ _, hn⟩)
      exact (Nat.not_succ_le_self i.val) hj
    simpa [j, pow_succ] using D.cell_diameter ω j he
  have hi := single_le_sum (f := fun j => D.edgeCost ω j x y)
    (fun j _ => D.edge_nonneg ω j x y) (mem_univ i)
  rw [edgeCost, ite_eq_right (mem_filter.mp (S.max'_mem hs)).2] at hi
  have hr : (D.dist x y : ℝ) ≤ 4^i.val * 4 := by exact_mod_cast hd
  linarith

theorem tree_diameter (ω : Tape X (N+1)) (x y : X) :
    D.treeDist ω x y ≤ 2 * (4/3 * 4^N) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (sum_le_sum (g := fun i : Fin (N+1) => (4 : ℝ)^i.val) ?_) ?_
  · intro i _
    unfold edgeCost
    split <;> first | exact le_rfl | positivity
  · rw [Fin.sum_univ_eq_sum_range (fun i => (4 : ℝ)^i)]
    exact geometric_length N

theorem normalized_bounds {k : ℕ} (hk : 0 < k) (ω : Tape X (topLevel k+1))
    (x y : X) (hd : D.dist x y ≤ k^2) :
    (D.dist x y : ℝ) ≤ 2 * D.treeDist ω x y ∧ D.treeDist ω x y ≤ 64/3 * (k : ℝ)^2 := by
  obtain ⟨hl, hu⟩ := topLevel_bounds hk
  refine ⟨D.dominates ω x y (by omega), (D.tree_diameter ω x y).trans ?_⟩
  have h : (4 : ℝ)^topLevel k ≤ 8*(k : ℝ)^2 := by exact_mod_cast hu
  linarith

end SiteMetric
end OnlineMetricMatching.PathAllocation
