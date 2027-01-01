module

public import OnlineMetricMatching.PathAllocation.Routes.RoutePriceSlots

/-!
# From vertex prices to row prices

`rowPrices` restricts the original price to the live leaves and evaluates the
largest extension at every vertex. `gap_telescope` recovers its leaf values.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- Child price minus parent price, padded by zero away from the child's height. -/
def slotGap (g : H.Vertex → ℝ) (e : Fin N × H.Vertex) :=
  if H.ht e.2 = e.1.val then g e.2 - g (H.parent e.2) else 0

theorem gap_bound {g : H.Vertex → ℝ} (hg : PriceLip H.dist g) (e : Fin N × H.Vertex) :
    -((4 : ℝ) ^ e.1.val) ≤ H.slotGap g e ∧ H.slotGap g e ≤ (4 : ℝ) ^ e.1.val := by
  unfold slotGap
  split
  · rename_i he
    have hd := H.dist_parent (he.trans_lt e.1.isLt)
    rw [len, he] at hd
    have h := hg (H.parent e.2) e.2
    rw [H.dist_symm, hd] at h
    exact ⟨by linarith, (hg _ _).trans hd.le⟩
  · exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩

variable [Fintype X] [Nonempty X]

/-- Gaps on the occupied slots telescope along the site's chain of parents. -/
theorem gap_telescope (g : H.Vertex → ℝ) (y : X) :
    g H.root + ∑ e, H.slotGap g e * H.slotVisit e y = g (H.leaf y) := by
  rw [H.sum_visits]
  have step (i : Fin N) : H.slotGap g (i, H.node i.val y) =
      g (H.node i.val y) - g (H.node (i.val + 1) y) := by
    simp [slotGap, H.ht_node _ _ i.isLt.le, H.parent_node y i.isLt.le]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (H.node i y) - g (H.node (i+1) y)),
    sum_range_sub' (fun i ↦ g (H.node i y)), H.node_top]
  simp [leaf]

variable (S : Finset X) (hS : S.Nonempty) (x : X) (f : H.Vertex → ℝ)
  (hf : PriceLip H.dist f) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1)

/-- Maximal vertex extension from the live leaves. -/
def rowExtension (S : Finset X) (hS : S.Nonempty) (f : H.Vertex → ℝ) :=
  largestExtension H.dist f (H.support S) (hS.image H.leaf)

omit [Fintype X] [Nonempty X] in
theorem support_min (w : H.Vertex → ℝ) :
    IsLeast (Set.range fun s : S ↦ w (H.leaf s))
      ((H.support S).inf' (hS.image H.leaf) w) := by
  constructor
  · obtain ⟨v, hv, he⟩ := exists_mem_eq_inf' (hS.image H.leaf) w
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    exact ⟨⟨s, hs⟩, he.symm⟩
  · rintro _ ⟨s, rfl⟩
    exact inf'_le w (mem_image_of_mem H.leaf s.property)

/-- The price inputs for a row. The live type is the subtype of available sites. -/
def rowPrices (S : Finset X) (hS : S.Nonempty) (x : X) (f : H.Vertex → ℝ)
    (hf : PriceLip H.dist f) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1) :
    RowCharge.Prices X (Fin N × H.Vertex) S where
  x := x
  live := Subtype.val
  f s := f (H.leaf s)
  d y z := H.dist (H.leaf y) (H.leaf z)
  nonneg _ _ := H.dist_nonneg _ _
  tri _ _ := H.dist_tri _ _ _
  g y := H.rowExtension S hS f (H.leaf y)
  extend y := H.support_min S hS (fun v ↦ f v + H.dist (H.leaf y) v)
  half := (H.support S).inf' (hS.image H.leaf) fun v ↦ f v + H.dist (H.leaf x) v / 2
  service := H.support_min S hS (fun v ↦ f v + H.dist (H.leaf x) v / 2)
  root := H.rowExtension S hS f H.root
  r e := (4 : ℝ) ^ e.1.val
  radius _ := by positivity
  b := H.slotGap (H.rowExtension S hS f)
  lip := H.gap_bound (largestExtension_spec H.dist_self H.dist_tri hf
    (show (H.support S).Nonempty from hS.image H.leaf)).1
  visit := H.slotVisit
  path e y := by unfold slotVisit; split <;> simp
  telescope := H.gap_telescope _
  ρ := ρ
  discount := hρ
  ancestors := H.slotAncestors S
  dead := H.deadPath S
  inside := H.ancestors_inside S
  below y a _ := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (H.below_slot S y a)
    intro e _
    split_ifs <;> rfl
  separates := H.dead_separates S

/-- The discount counts precisely the strict dead nonroot ancestors. -/
theorem rowPrices_disc (e : Fin N × H.Vertex) :
    (H.rowPrices S hS x f hf ρ hρ).disc e = ρ ^ (H.lost S e.2).card := by
  simp [RowCharge.Prices.disc, rowPrices, slotAncestors]

end OnlineMetricMatching.PathAllocation.RouteTree
