module

public import OnlineMetricMatching.Model

/-!
# Pooling virtual supply

A plan stores ticks. The row index is virtual, the column index physical.
Routing whole rows preserves the physical marginal. The same movement estimate
controls both a Lipschitz price change and the increase in transport cost.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.Transport
open Finset

variable {X : Type} [Fintype X]

abbrev Plan (X : Type) := X → X → ℕ

def row (T : Plan X) (i : X) := ∑ j, T i j

def col (T : Plan X) (j : X) := ∑ i, T i j

def live (T : Plan X) := univ.filter fun i => 0 < row T i

@[simp] theorem mem_live {T : Plan X} {i : X} : i ∈ live T ↔ 0 < row T i := by
  simp [live]

theorem marginal_total (T : Plan X) : ∑ i, row T i = ∑ j, col T j := sum_comm

/-- Only these properties of the tree are used. -/
structure Geometry (d : X → X → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ d i j
  self : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  bound : ∀ i j, d i j ≤ D
  diameter : 0 ≤ D

/-- Choose any large row if possible, otherwise any positive one. -/
def Target (G : ℕ) (T : Plan X) (b : X) : Prop :=
  0 < row T b ∧ (∀ i, G ≤ row T i → G ≤ row T b)

theorem target_exists {G : ℕ} {T : Plan X} (hG : 0 < G) (h : G ≤ ∑ i, row T i) :
    ∃ b, Target G T b := by
  by_cases e : ∃ b, G ≤ row T b
  · obtain ⟨b, hb⟩ := e
    exact ⟨b, hG.trans_le hb, fun _ _ => hb⟩
  · have hp : ∃ b, 0 < row T b := by
      by_contra! hn
      have hz := sum_eq_zero (s := (univ : Finset X)) (f := row T)
        (fun i _ => Nat.eq_zero_of_le_zero (hn i))
      omega
    obtain ⟨b, hb⟩ := hp
    exact ⟨b, hb, fun i hi => (e ⟨i, hi⟩).elim⟩

def route (G : ℕ) (T : Plan X) (b i : X) := if row T i < G then b else i

variable [DecidableEq X]

def pool (G : ℕ) (T : Plan X) (b : X) : Plan X :=
  fun k j => ∑ i, if route G T b i = k then T i j else 0

variable {G : ℕ} {T : Plan X} {b : X} {d : X → X → ℝ} {D : ℝ}

theorem pool_col (G : ℕ) (T : Plan X) (b j : X) :
    col (pool G T b) j = col T j := by
  unfold col pool
  rw [sum_comm]
  simp

theorem pool_row (G : ℕ) (T : Plan X) (b k : X) :
    row (pool G T b) k = ∑ i, if route G T b i = k then row T i else 0 := by
  unfold row pool
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by by_cases h : route G T b i = k <;> simp [h]

theorem pool_other {k : X} (hk : k ≠ b) :
    row (pool G T b) k = if row T k < G then 0 else row T k := by
  rw [pool_row, sum_eq_single k]
  · unfold route
    split <;> simp [hk.symm]
  · intro i _ hi
    unfold route
    split
    · simp [hk.symm]
    · simp
  · simp

theorem pool_live (hb : Target G T b) : live (pool G T b) ⊆ live T := by
  intro i hi
  rw [mem_live] at hi ⊢
  by_cases h : i = b
  · exact h.symm ▸ hb.1
  rw [pool_other h] at hi
  split at hi <;> omega

theorem pool_floor (hb : Target G T b) (ht : G ≤ ∑ i, row T i)
    (i : X) (hi : i ∈ live (pool G T b)) : G ≤ row (pool G T b) i := by
  by_cases h : i = b
  · subst i
    rw [pool_row]
    by_cases hbig : G ≤ row T b
    · have hs := single_le_sum (s := univ)
        (f := fun k => if route G T b k = b then row T k else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ b)
      simpa [route] using le_trans (show G ≤ if route G T b b = b then row T b else 0 by
        simpa [route] using hbig) hs
    · have hall (k : X) : row T k < G := lt_of_not_ge fun hk => hbig (hb.2 k hk)
      simpa [route, hall] using ht
  rw [mem_live, pool_other h] at hi
  rw [pool_other h]
  split at hi <;> split <;> omega

/-- Price and distance sums are measured in units, with G ticks per unit. -/
def value (G : ℕ) (a : X → ℕ) (f : X → ℝ) : ℝ := (∑ i, (a i : ℝ) * f i) / G

def cost (d : X → X → ℝ) (G : ℕ) (x : X) (a : X → ℕ) := value G a (d x)

def movement (d : X → X → ℝ) (G : ℕ) (T : Plan X) (b : X) :=
  value G (row T) fun i => d i (route G T b i)

def freight (d : X → X → ℝ) (G : ℕ) (T : Plan X) :=
  (∑ i, ∑ j, (T i j : ℝ) * d i j) / G

theorem pool_value (G : ℕ) (T : Plan X) (b : X) (f : X → ℝ) :
    value G (row (pool G T b)) f = value G (row T) (fun i => f (route G T b i)) := by
  unfold value
  simp only [pool_row, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem price_change (f : X → ℝ) (hf : ∀ i j, f i - f j ≤ d i j) :
    value G (row T) f - value G (row (pool G T b)) f ≤ movement d G T b := by
  rw [pool_value]
  unfold movement value
  rw [← sub_div, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hf _ _) (by positivity)

theorem pool_freight (hd : Geometry d D) :
    freight d G (pool G T b) ≤ freight d G T + movement d G T b := by
  unfold freight movement value
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [pool, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [row, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_comm, hd.symm i (route G T b i)]
  exact hd.triangle _ _ _

theorem movement_le (hd : Geometry d D) (hb : Target G T b) (hG : 0 < G) :
    movement d G T b ≤ ((live T).card : ℝ) * D - ((live (pool G T b)).card : ℝ) * D := by
  have card (A : Plan X) : ((live A).card : ℝ) * D =
      ∑ i, if 0 < row A i then D else 0 := by
    rw [← sum_filter]
    simp [live]
  rw [card, card, ← sum_sub_distrib]
  unfold movement value
  rw [div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [← div_eq_mul_inv]
  by_cases hi : 0 < row T i
  · rw [ite_eq_left hi]
    by_cases hr : route G T b i = i
    · rw [hr, hd.self, mul_zero, zero_div]
      split <;> linarith [hd.diameter]
    have hi' : row T i < G := by by_contra! h; simp [route, h] at hr
    have hib : i ≠ b := by intro h; subst i; simp [route] at hr
    rw [pool_other hib, ite_eq_left hi', ite_eq_right (lt_irrefl _), sub_zero]
    apply (div_le_iff₀ (by exact_mod_cast hG : (0 : ℝ) < G)).2
    rw [mul_comm D]
    exact mul_le_mul (by exact_mod_cast hi'.le) (hd.bound _ _) (hd.nonneg _ _) (by positivity)
  · have hz : row T i = 0 := by omega
    have hn : ¬ 0 < row (pool G T b) i :=
      fun h => hi (mem_live.mp (pool_live hb (mem_live.mpr h)))
    simp [hz, hn]

end OnlineMetricMatching.PathAllocation.Transport
