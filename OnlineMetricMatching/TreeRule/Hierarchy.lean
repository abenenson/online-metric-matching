module

public import OnlineMetricMatching.TreeRule.NodeCost

/-!
# Finite hierarchies with consecutive splits

Height zero is the singleton partition. Height j+1 is the partition just
before split j. The same partition can appear at several heights. The recursive rule restricts
to a child by lowering the height.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function
open scoped Classical

/-- A hierarchy with top split J. Only heights through J+1 are used. -/
structure Hierarchy (X : Type) [Fintype X] where
  J : ℕ
  cell : ℕ → X → Finset X
  mem : ∀ l x, x ∈ cell l x
  same : ∀ l x y, y ∈ cell l x → cell l y = cell l x
  refine : ∀ l, l ≤ J → ∀ x, cell l x ⊆ cell (l + 1) x
  bottom : ∀ x, cell 0 x = {x}
  top : ∀ x, cell (J + 1) x = univ

namespace Hierarchy
variable {X S : Type} [Fintype X] (H : Hierarchy X) {j : ℕ} {u : Finset X}

/-- Cells at height l that meet u. -/
def below (l : ℕ) (u : Finset X) := u.image (H.cell l)

/-- A node at height l. -/
def Node (l : ℕ) (u : Finset X) := ∃ x, H.cell l x = u

def children (j : ℕ) (u : Finset X) (i : H.below j u) : Finset X := i.val

theorem cell_eq (h : H.Node j u) {x : X} (hx : x ∈ u) : H.cell j x = u := by
  obtain ⟨y, rfl⟩ := h
  exact H.same _ _ _ hx

theorem split (hj : j ≤ H.J) (h : H.Node (j + 1) u) :
    Split u (H.children j u) where
  inside i := by
    obtain ⟨x, hx, he⟩ := mem_image.mp i.property
    rw [children, ← he]
    exact (H.refine j hj x).trans (H.cell_eq h hx).subset
  unique i k x hi hk := by
    have aux (a : H.below j u) (ha : x ∈ H.children j u a) : H.cell j x = a.val := by
      obtain ⟨y, _, hy⟩ := mem_image.mp a.property
      exact H.cell_eq ⟨y, hy⟩ ha
    exact Subtype.ext ((aux i hi).symm.trans (aux k hk))
  cover x hx := ⟨⟨_, mem_image_of_mem _ hx⟩, H.mem j x⟩

/-- Number of descendants d+1 edges below a node at split j. -/
def count (j : ℕ) (u : Finset X) (d : Fin (j + 1)) := (H.below (j - d.val) u).card

/-- The local weight sums the rates of descendant counts with a discount for depth. -/
def weight (j : ℕ) (u : Finset X) : ℝ :=
  1 + ∑ d : Fin (j + 1), (1 / 2 : ℝ) ^ (d.val + 1) * (d.val + 2 : ℝ)^2 *
    rate (H.count j u d)

theorem positive (h : H.Node (j + 1) u) (d : Fin (j + 1)) : 1 ≤ H.count j u d := by
  obtain ⟨x, rfl⟩ := h
  exact card_pos.mpr ⟨_, mem_image_of_mem _ (H.mem _ x)⟩

def number (j : ℕ) (u : Finset X) (d : Fin (j + 1)) :
    (H.below (j - d.val) u) ≃ Fin (H.count j u d) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def plan (v : S → X) (h : H.Node (j + 1) u) : Plan S (j + 1) where
  count := H.count j u
  pos := H.positive h
  tag d s := if hs : v s ∈ u then H.number j u d ⟨_, mem_image_of_mem _ hs⟩
    else ⟨0, H.positive h d⟩

theorem first (h : H.Node (j + 1) u) {x y : X} (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) :
    ∃ d : Fin (j + 1), H.cell (j - d.val) x ≠ H.cell (j - d.val) y ∧
      H.cell (j - d.val + 1) x = H.cell (j - d.val + 1) y := by
  have he : ∃ d : ℕ, d ≤ j ∧ H.cell (j - d) x ≠ H.cell (j - d) y :=
    ⟨j, le_rfl, by simp [H.bottom, hne]⟩
  let d := Nat.find he
  have hd : d ≤ j := (Nat.find_spec he).1
  refine ⟨⟨d, Nat.lt_succ_of_le hd⟩, (Nat.find_spec he).2, ?_⟩
  change H.cell (j - d + 1) x = H.cell (j - d + 1) y
  by_cases hz : d = 0
  · rw [hz, Nat.sub_zero, H.cell_eq h hx, H.cell_eq h hy]
  rw [show j - d + 1 = j - (d - 1) by omega]
  exact of_not_not fun hn ↦ Nat.find_min he (show d - 1 < d by omega) ⟨by omega, hn⟩

variable [MetricSpace X] {A : ℝ}

def Diameters (A : ℝ) : Prop :=
  ∀ j ≤ H.J, ∀ x y, H.cell (j + 1) x = H.cell (j + 1) y → dist x y ≤ A * 2 ^ j

theorem geometry [Fintype S] (v : S → X) (ha : 0 ≤ A) (hd : H.Diameters A)
    (hj : j ≤ H.J) (h : H.Node (j + 1) u) :
    Geometry v u (A * 2 ^ j) (H.plan v h) := by
  refine ⟨by positivity, fun x hx y hy ↦ hd j hj x y
    ((H.cell_eq h hx).trans (H.cell_eq h hy).symm), ?_⟩
  intro s hs i hi
  have hs' := mem_pool.mp hs
  have hi' := mem_pool.mp hi
  have hn (d : Fin (j + 1)) (_ : d ∈ univ) :
      0 ≤ A * 2 ^ j * (1 / 2 : ℝ) ^ d.val * (H.plan v h).cross d s i := by
    unfold Plan.cross
    split <;> positivity
  by_cases he : v s = v i
  · rw [he, dist_self]; exact sum_nonneg hn
  obtain ⟨d, hc, hp⟩ := H.first h hs' hi' he
  have hne : (H.plan v h).addr d i ≠ (H.plan v h).addr d s := by
    intro e
    have ht : (H.plan v h).tag d i = (H.plan v h).tag d s := eq_of_heq (Sigma.mk.inj e).2
    simp only [plan, dite_eq_left hi', dite_eq_left hs'] at ht
    exact hc (congrArg Subtype.val ((H.number j u d).injective ht)).symm
  apply le_trans _ (single_le_sum hn (mem_univ d))
  rw [Plan.cross, ite_eq_right hne, mul_one, mul_assoc, div_pow, one_pow, ← mul_div_assoc,
    mul_one, div_eq_mul_inv, ← pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) (Nat.le_of_lt_succ d.isLt)]
  exact hd _ ((Nat.sub_le _ _).trans hj) _ _ hp

end Hierarchy
end OnlineMetricMatching.Tree
