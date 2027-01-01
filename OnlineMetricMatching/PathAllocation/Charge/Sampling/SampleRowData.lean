module

public import OnlineMetricMatching.PathAllocation.Coverage.SampleMenu
public import OnlineMetricMatching.PathAllocation.Routes.RoutePrice
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.ReferenceCost

/-!
# A priced row on the sampled hierarchy

`ref` is the normalized law on occupied names. `row` combines that law,
the sampled menu and the maximal price extension from the available sites.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRow

open Finset
open scoped Classical
open SampleTree (H)
open SampleMenu (B Choice bins lo)
open ReferenceCost (names mem_names)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
    (D : SiteMetric X) (ω : Tape X (n+1))

section
variable (k : ℕ) (x : X) (R : ℝ)
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R)

/-- The first doubling index guaranteed to cover the whole normalized space
even at the smallest mark. -/
def last (k : ℕ) := Nat.clog 2 (k^3)

include hk hR in
theorem positive : 0 < R := by
  have : 0 < k := hk
  exact lt_of_lt_of_le (by positivity) hR

omit [Fintype X] in
include hd hb hk hR in
theorem covers (y : X) : dist x y ≤ R * 2 ^ last k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have he : (k : ℝ)^3 ≤ 2 ^ last k := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (k^3)
  rw [hd]
  calc
    _ ≤ (k : ℝ)^2 := by exact_mod_cast hb x y
    _ = 1 / (k : ℝ) * (k : ℝ)^3 := by field_simp
    _ ≤ _ := mul_le_mul hR he (by positivity) (positive k R hk hR).le

/-- Occupied vertex names on the j-th marked ball. -/
def hit (i : Fin (n+1)) (j : ℕ) :=
  names (dist x) ((H D ω).node i.val) (R * 2^j)

include hk hR in
theorem hit_home (i : Fin (n+1)) (j : ℕ) :
    (H D ω).node i.val x ∈ hit D ω x R i j := by
  have := positive k R hk hR
  exact mem_names _ _ (by rw [dist_self]; positivity)

include hd hb hk hR in
theorem ref_spec (i : Fin (n+1)) :
    let q := RowCharge.referenceLaw (hit D ω x R i) (last k)
    (∀ v, 0 ≤ q v) ∧ (∑ v, q v) = 1 ∧ ∀ y, 0 < q ((H D ω).node i.val y) := by
  obtain ⟨hn,ht,hp⟩ := RowCharge.reference_valid (hit D ω x R i)
    (fun j ↦ ⟨_,hit_home D ω k x R hk hR i j⟩) (last k)
  exact ⟨hn,ht,fun y ↦ hp _ (mem_names _ _ (covers D k x R hd hb hk hR y))⟩

end

/-- Reference probabilities for the actual level, with full mass. -/
def ref (k : ℕ) (x : X) (R : ℝ)
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R) (i : Fin (n+1)) : SampleMenu.Ref D ω i where
  val := RowCharge.referenceLaw (hit D ω x R i) (last k)
  nn := (ref_spec D ω k x R hd hb hk hR i).1
  total := (ref_spec D ω k x R hd hb hk hR i).2.1.le
  pos := (ref_spec D ω k x R hd hb hk hR i).2.2

theorem bin_count (k : ℕ) : (Fintype.card (B k) : ℝ) = (SampleTree.top k : ℝ) + 1 := by
  have hc : Fintype.card (B k) = (SampleTree.exponents k).card :=
    Fintype.card_coe (SampleTree.exponents k)
  rw [hc, SampleTree.exponents, card_range, Nat.cast_add, Nat.cast_one]

variable [Nonempty X]

/-- The rectangular row retains a slot for every vertex at each scale. -/
def row (k J : ℕ) (x : X) (R : ℝ)
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R) (S : Finset X) (hS : S.Nonempty)
    (f : (H D ω).Vertex → ℝ) (hf : PriceLip (H D ω).dist f) (ρ : ℝ)
    (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1) :
    RowCharge.Row X S (Fin (n+1)) (H D ω).Vertex (B k) (Choice n k) where
  P := (H D ω).rowPrices S hS x f hf ρ hρ
  mark := R
  positive := positive k R hk hR
  lower := lo
  scale := SampleMenu.lo_pos
  bins := bins k x
  W := 5 * J
  width := by positivity
  M := (SampleTree.top k : ℝ) + 1
  names := le_add_of_nonneg_left (by positivity)
  count := (bin_count k).le
  lev i := SampleMenu.lev D ω k J x i hd hb (ref D ω k x R hd hb hk hR i)
  length _ := rfl
  visits e y := by
    simp only [RouteTree.rowPrices, RouteTree.slotVisit, SampleMenu.lev]
    split
    · rename_i h
      exact (ite_eq_left h).symm
    · rename_i h
      exact (ite_eq_right h).symm
  distance := (H D ω).row_distance x

end OnlineMetricMatching.PathAllocation.SampleRow
