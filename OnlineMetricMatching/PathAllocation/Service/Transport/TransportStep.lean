module

public import OnlineMetricMatching.PathAllocation.Service.Transport.Pooling

/-!
# Serving one unit from an integral plan

The traversal may use any enumeration of the columns. The analysis uses
only its row sums and entrywise bounds, so it also applies to other splits.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.Transport
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Scan the columns in order, reducing the remaining demand at each head. -/
def draw (s : X → ℕ) : List X → ℕ → X → ℕ
  | [], _, _ => 0
  | j :: js, a, k => if k = j then min a (s j) else draw s js (a - s j) k

omit [Fintype X] in
theorem draw_le (s : X → ℕ) (js : List X) (a : ℕ) (k : X) : draw s js a k ≤ s k := by
  induction js generalizing a with
  | nil => simp [draw]
  | cons j js ih =>
    by_cases h : k = j
    · subst k; simp [draw]
    · simpa [draw, h] using ih (a - s j)

omit [Fintype X] in
theorem draw_sum (s : X → ℕ) (js : List X) (h : js.Nodup) (a : ℕ) :
    ∑ k ∈ js.toFinset, draw s js a k = min a (∑ k ∈ js.toFinset, s k) := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp h
    have hm : j ∉ js.toFinset := by simpa
    have he : ∑ k ∈ js.toFinset, draw s (j :: js) a k =
        ∑ k ∈ js.toFinset, draw s js (a - s j) k := by
      refine sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := by intro e; subst k; contradiction
      simp [draw, hkj]
    rw [List.toFinset_cons, sum_insert hm, sum_insert hm, he, ih hn]
    simp only [draw, ↓reduceIte]
    omega

/-- The state transition, including the plan U spent on the request. -/
structure Step (G : ℕ) (T : Plan X) (b : X) (a : X → ℕ) (U R : Plan X) : Prop where
  target : Target G T b
  total : ∑ i, a i = G
  service : row U = a
  split : ∀ i j, R i j + U i j = pool G T b i j

variable {G : ℕ} {T U R : Plan X} {b x : X} {a : X → ℕ} {d : X → X → ℝ} {D : ℝ}

def spend (js : List X) (P : Plan X) (a : X → ℕ) : Plan X :=
  fun i => draw (P i) js (a i)

/-- Any service on the pooled support is feasible. No future information
is used to choose the physical service or the next plan. -/
theorem step_of_service (js : List X) (hn : js.Nodup) (he : js.toFinset = univ)
    (ht : G ≤ ∑ i, row T i) (hb : Target G T b)
    (ha : ∑ i, a i = G) (hs : ∀ i, 0 < a i → i ∈ live (pool G T b)) :
    Step G T b a (spend js (pool G T b) a) (pool G T b - spend js (pool G T b) a) := by
  refine ⟨hb, ha, ?_, fun i j => Nat.sub_add_cancel (draw_le _ _ _ _)⟩
  funext i
  have hi : a i ≤ row (pool G T b) i := by
    by_cases hp : 0 < a i
    · have hle := single_le_sum (s := univ) (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact hle.trans (ha.le.trans (pool_floor hb ht i (hs i hp)))
    · omega
  have h := draw_sum (pool G T b i) js hn (a i)
  unfold row at hi
  rw [he, min_eq_left hi] at h
  exact h

namespace Step

variable (s : Step G T b a U R)
include s

theorem virtual (i : X) : row R i + a i = row (pool G T b) i := by
  rw [← s.service]
  simp only [row, ← sum_add_distrib, s.split]

theorem physical (j : X) : col R j + col U j = col T j := by
  simp only [col, ← sum_add_distrib, s.split]
  exact pool_col _ _ _ _

theorem size : ∑ j, col U j = G := by
  rw [← marginal_total, s.service, s.total]

theorem remaining : (∑ j, col R j) + G = ∑ j, col T j := by
  rw [← s.size, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => s.physical j

theorem shrink : live R ⊆ live (pool G T b) := by
  intro i hi
  rw [mem_live] at hi ⊢
  rw [← s.virtual]
  omega

theorem support : live R ⊆ live T := s.shrink.trans (pool_live s.target)

theorem loss (hd : Geometry d D) (hG : 0 < G) :
    movement d G T b ≤ ((live T).card : ℝ) * D - ((live R).card : ℝ) * D := by
  apply (movement_le hd s.target hG).trans
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card s.shrink) hd.diameter) _

theorem freight_split : freight d G R + freight d G U = freight d G (pool G T b) := by
  unfold freight
  simp only [← add_div, ← sum_add_distrib, ← add_mul, ← Nat.cast_add, s.split]

theorem amortized (hd : Geometry d D) (x : X) :
    cost d G x (col U) + freight d G R ≤
      cost d G x a + freight d G T + movement d G T b := by
  have h : cost d G x (col U) ≤ cost d G x a + freight d G U := by
    rw [← s.service]
    unfold cost value freight col row
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hd.triangle x i j) (by positivity)
  linarith only [h, s.freight_split (d := d), pool_freight hd (G := G) (T := T) (b := b)]

end Step

def diagonal (q : X → ℕ) : Plan X := fun i j => if i = j then q i else 0

@[simp] theorem diagonal_col (q : X → ℕ) : col (diagonal q) = q := by
  funext j
  simp [diagonal, col]

@[simp] theorem diagonal_row (q : X → ℕ) : row (diagonal q) = q := by
  funext i
  simp [diagonal, row]

theorem diagonal_free (hd : Geometry d D) (q : X → ℕ) :
    freight d G (diagonal q) = 0 := by
  simp [freight, diagonal, ite_mul, hd.self]

omit [DecidableEq X] in
theorem freight_nonneg (hd : Geometry d D) (G : ℕ) (T : Plan X) :
    0 ≤ freight d G T :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (hd.nonneg _ _)) (by positivity)

end OnlineMetricMatching.PathAllocation.Transport
