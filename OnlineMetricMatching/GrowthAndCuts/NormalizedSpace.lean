module

public import OnlineMetricMatching.Model
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
# Normalized spaces and dyadic scales

The distance reduction bounds the cardinality, separation and diameter of a component.
The shared threshold uses its closed balls, and the tree comparison uses the number of
dyadic levels. Here K uses natural logarithms, as in the final guarantee.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Scales
open Finset Real
open scoped Classical

def K (k : ℕ) : ℝ := 10 + log k

def L (k : ℕ) := ⌈2 * log k / log 2⌉₊

def levels (k : ℕ) := range (L k + 1)

/-- The rescaled instance. -/
structure Space (k : ℕ) (X : Type) [MetricSpace X] [Fintype X] : Prop where
  positive : 1 ≤ k
  size : Fintype.card X ≤ k
  separated : ∀ x y : X, x ≠ y → 1 ≤ dist x y
  diam : ∀ x y : X, dist x y ≤ 2 ^ L k

variable {X : Type} [MetricSpace X] [Fintype X] {k : ℕ}

def ball (i : ℤ) (x : X) := univ.filter fun y ↦ dist x y ≤ (2 : ℝ) ^ i

def near (x : X) (A : Finset X) (r : ℝ) := ∃ y ∈ A, dist x y ≤ r

/-- Net and coloring data for one group at a split. -/
structure Net (X : Type) where
  centers : Finset X
  color : X → ℕ
  count : ℕ

abbrev Mean (Ω : Type) := (Ω → ℝ) → ℝ

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

lemma log_k (hk : 1 ≤ k) : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)

lemma K_ge (hk : 1 ≤ k) : 10 ≤ K k := le_add_of_nonneg_right (log_k hk)

lemma K_pos (hk : 1 ≤ k) : 0 < K k := by linarith [K_ge hk]

lemma logK_pos (hk : 1 ≤ k) : 0 < log (K k) := log_pos (by linarith [K_ge hk])

lemma L_bound (hk : 1 ≤ k) : (L k : ℝ) ≤ 4 * log k + 1 := by
  have h := log_k hk
  have hp : 1 / 2 < log 2 := by linarith [log_two_gt_d9]
  have hl : 0 < log 2 := by linarith
  have hd : 2 * log k / log 2 ≤ 4 * log k := by
    rw [div_le_iff₀ hl]
    nlinarith
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * log k / log 2)).le.trans
    (add_le_add_left hd _)

lemma ball_one (i : ℤ) (x : X) : 1 ≤ ((ball i x).card : ℝ) := by
  have h : 0 < (ball i x).card := card_pos.mpr ⟨x, by
    simp only [ball, mem_filter, mem_univ, true_and, dist_self]
    positivity⟩
  exact_mod_cast h

lemma log2_pos : 0 < log 2 := by linarith [log_two_gt_d9]

lemma dyadic_bracket {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ i ∈ range (⌈log b / log 2⌉₊ + 1), (2 : ℝ) ^ i ≤ a ∧ a ≤ 2 * 2 ^ i := by
  let i := ⌊log a / log 2⌋₊
  have hp : 0 < a := by linarith
  have h := log_le_log hp hab
  have h₀ : (i : ℝ) ≤ log a / log 2 :=
    Nat.floor_le (div_nonneg (log_nonneg ha) log2_pos.le)
  have h₁ := Nat.lt_floor_add_one (log a / log 2)
  have h₂ : (i : ℝ) ≤ ⌈log b / log 2⌉₊ :=
    h₀.trans ((div_le_div_of_nonneg_right h log2_pos.le).trans (Nat.le_ceil _))
  refine ⟨i, mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h₂)), ?_, ?_⟩
  · rw [← log_le_log_iff (by positivity) hp, log_pow]
    exact (le_div_iff₀ log2_pos).mp h₀
  · rw [← log_le_log_iff hp (by positivity), log_mul (by norm_num) (by positivity), log_pow]
    have h₃ : log a < ((i : ℝ) + 1) * log 2 := (div_lt_iff₀ log2_pos).mp h₁
    linarith

def ell (k : ℕ) := 1 + log (K k)

lemma ell_ge (hk : 1 ≤ k) : 1 ≤ ell k := le_add_of_nonneg_right (logK_pos hk).le

lemma dyadic_sum (S : Finset ℕ) {u : ℝ} (hu : 0 ≤ u) (hs : ∀ i ∈ S, (2:ℝ)^i ≤ u) :
    (∑ i ∈ S, (2:ℝ)^i) ≤ 2 * u := by
  by_cases h : S.Nonempty
  · have hsub : S ⊆ range (S.max' h + 1) :=
      fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
    have ht := geom_sum_mul (2:ℝ) (S.max' h + 1)
    rw [pow_succ] at ht
    linarith [hs _ (max'_mem S h)]
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
  positivity

end OnlineMetricMatching.Scales
