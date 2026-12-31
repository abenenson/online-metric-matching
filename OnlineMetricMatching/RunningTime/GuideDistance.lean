module

public import OnlineMetricMatching.RunningTime.GuideDistance.ExactDistance

/-!
# Work of the finite guide distance calculation

With the two lists of centers and the geometry tables (group, color, scale,
period, price weight and stop charge) available, charge scalar operations,
comparisons, table reads and finite reductions. A scan visits centers, never
the possibly much larger palette. These are mathematical operation counts
before translating the loops and table accesses to machine instructions.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset Real SegmentGuides
open Scales (Space levels L)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k j r : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}

namespace DistanceWork
open Direction

structure Result where
  value : ℝ
  work : ℕ

def atom (v : ℝ) : Result := ⟨v,1⟩

def binary (op : ℝ → ℝ → ℝ) (a b : Result) : Result :=
  ⟨op a.value b.value,a.work + b.work + 1⟩

def sumOver (S : Finset ℕ) (f : ℕ → Result) : Result :=
  ⟨∑ i ∈ S, (f i).value,1 + ∑ i ∈ S, ((f i).work + 2)⟩

def maximum {α : Type} (S : Finset α) (f : α → Result) : Result :=
  ⟨if h : S.Nonempty then S.sup' h (fun i ↦ (f i).value) else 0,
   1 + ∑ i ∈ S, ((f i).work + 2)⟩

def minimum {α : Type} (S : Finset α) (f : α → Result) : Result :=
  ⟨if h : S.Nonempty then S.inf' h (fun i ↦ (f i).value) else 0,
   1 + ∑ i ∈ S, ((f i).work + 2)⟩

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r j : ℕ) (x y : X)

/-- Charge ten slots for selecting the discount by group, split bit and color.
The distance query, scale read, division and subtraction are separate. -/
def netPass (g : Key) (c : ℕ) (t : ℝ) :=
  let h := group k u σ j x
  minimum (N j h).centers fun a ↦ binary (· - ·)
    (binary (· / ·) (atom (dist x a)) (atom (R j)))
    ⟨if h = g ∧ (N j h).color a = c then t else 0,10⟩

def center (a : X) :=
  let g := group k u σ j y
  let f := netPass k u σ N j x g ((N j g).color a)
  let A := atom (p k u σ r j x)
  let B := atom (p k u σ r j y)
  let d := binary (· / ·) (atom (dist y a)) (atom (R j))
  let b := binary (· - ·) (binary (· + ·) (f 1) (atom 1)) (f 0)
  let score := fun l t ↦ binary (· - ·) (binary (· * ·) A l)
    (binary (· * ·) B (binary (· - ·) d t))
  binary max (score (f 0) b) (score (f 1) (atom 1))

def hingeSum :=
  sumOver (range (hingeCount k)) fun i ↦ binary max (atom 0)
    (binary (· - ·) (atom (p k u σ r j x)) (binary (· / ·) (atom (R i)) (atom (m k))))

def level :=
  binary (· * ·) (atom (R j)) (binary (· + ·)
    (maximum (N j (group k u σ j y)).centers (center k u σ N r j x y))
    (binary max (atom 0) (binary (· - ·) (hingeSum k u σ r j x) (hingeSum k u σ r j y))))

def direction :=
  binary (· + ·) (sumOver (levels k) fun i ↦ level k u σ N r i x y)
    (binary max (atom 0) (binary (· - ·) (atom (Z k u σ r x)) (atom (Z k u σ r y))))

def evaluate :=
  binary (· + ·) (atom (dist x y)) (binary max
    (direction k u σ N r x y) (direction k u σ N r y x))

theorem value : (evaluate k u σ N r x y).value = exactGuideDist k u σ N r x y := rfl

variable {k u σ N}

lemma centers_card (hk : Space k X) (N : Nets X) (g : Key) :
    (N j g).centers.card ≤ k := (card_le_univ _).trans hk.size

lemma scan_cost (hk : Space k X) (N : Nets X) (g : Key) (c : ℕ) (t : ℝ) :
    (netPass k u σ N j x g c t).work ≤ 1 + k * 16 := by
  simp only [netPass,minimum,binary,atom,sum_const,smul_eq_mul]
  have := centers_card j hk N (group k u σ j x)
  omega

lemma level_cost (hk : Space k X) (N : Nets X) :
    (level k u σ N r j x y).work ≤ 100 + k * (100 + 64*k) + 18 * hingeCount k := by
  have hc (a : X) : (center k u σ N r j x y a).work + 2 ≤ 100 + 64*k := by
    let g := group k u σ j y
    have h := scan_cost (u := u) (σ := σ) j x hk N g ((N j g).color a)
    simp only [center,binary,atom]
    have h0 := h 0
    have h1 := h 1
    unfold g at h0 h1
    omega
  let S := (N j (group k u σ j y)).centers
  have hh : (maximum S (center k u σ N r j x y)).work ≤ 1 + k * (100 + 64*k) := by
    apply Nat.add_le_add_left
    apply (sum_le_sum fun a _ ↦ hc a).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (centers_card j hk N _)
  unfold S at hh
  simp only [level,binary,atom,hingeSum,sumOver,sum_const,card_range,smul_eq_mul]
  omega

lemma bounds (hk : 1 ≤ k) : L k + 1 ≤ 100 * (k+1) ∧ hingeCount k ≤ 200 * (k+1) := by
  have hu := K_upper hk
  unfold Scales.K at hu
  have hl := log_le_sub_one_of_pos (K_pos k)
  have hl' := log_le_sub_one_of_pos (show (0:ℝ) < k by exact_mod_cast hk)
  have h : (L k : ℝ) + 1 ≤ 100 * (k+1 : ℝ) := by linarith [L_bound hk]
  have h' : 2 * (q k : ℝ) + 4 ≤ 200 * (k+1 : ℝ) := by linarith [q_bound k]
  unfold hingeCount
  exact ⟨by exact_mod_cast h,by exact_mod_cast h'⟩

lemma direction_cost (hk : Space k X) (N : Nets X) :
    (direction k u σ N r x y).work ≤ 400000 * (k+1)^3 := by
  have h (j : ℕ) : (level k u σ N r j x y).work + 2 ≤ 3900 * (k+1)^2 := by
    nlinarith [level_cost (u := u) (σ := σ) r j x y hk N,(bounds hk.positive).2]
  have ht := sum_le_sum (s := levels k) fun i _ ↦ h i
  rw [sum_const,smul_eq_mul,levels,card_range] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ (bounds hk.positive).1)
  simp only [direction,binary,atom,sumOver,levels]
  nlinarith

end DistanceWork

open DistanceWork

theorem exactGuideDist_count (hk : Space k X) (hn : Valid k u σ N) (r : ℕ) (x y : X) :
    (evaluate k u σ N r x y).value = guideDist k u σ N r x y ∧
    (evaluate k u σ N r x y).work ≤ 10^6 * (k+1)^3 := by
  refine ⟨exactGuideDist_eq hk hn r x y,?_⟩
  simp only [evaluate,binary,atom]
  have h₁ := direction_cost (u := u) (σ := σ) r x y hk N
  have h₂ := direction_cost (u := u) (σ := σ) r y x hk N
  have ht : 0 < (k+1)^3 := by positivity
  norm_num
  omega

end OnlineMetricMatching.RunningTime
