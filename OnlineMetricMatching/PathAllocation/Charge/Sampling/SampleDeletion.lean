module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleContest
public import OnlineMetricMatching.PathAllocation.Lift.SampleLift
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowCharge
public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulus
public import OnlineMetricMatching.PathAllocation.Laws.SeparateLawsDeletion

/-!
# Deleting a row from a sampled lift

`at_extension` compares the actual lift values at common extended prices.
`from_feasible` also pays for the extension from the original prices.
`reply` starts with any feasible plan and returns a minimizing site and
an optimal plan for the deleted laws. The two disagreement costs remain separate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleDeletion

open Finset
open scoped Classical
open SampleTree (H depth)
open SampleMenu (O)
open SampleParameters (Bounds beta delta rho)
open SampleLift (tree state base)

section Slots

variable {X C : Type} {N : ℕ} [Nonempty X] (G : RouteTree X C N)

/-- Padding uses the root sentinel of the separate laws. -/
private def index (e : Fin N × G.Vertex) :=
  if G.ht e.2 = e.1.val then e.2 else G.root

private theorem visit (e : Fin N × G.Vertex) (x : X) :
    G.slotVisit e x = @ite ℝ (index G e = G.root) (Classical.propDecidable _)
      0 (mark (G.cell (index G e) x)) := by
  unfold index
  by_cases h : G.ht e.2 = e.1.val
  · have hn := (G.ne_root e.2).mpr (h.trans_lt e.1.isLt)
    simp [h, hn, RouteTree.slotVisit, mark, RouteTree.cell, G.above_leaf]
  have hn : G.node e.1.val x ≠ e.2 := by
    rintro he
    exact h (he ▸ G.ht_node e.1.val x e.1.isLt.le)
  simp [h, RouteTree.slotVisit, hn]

end Slots

section General

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} {n : ℕ} (D : SiteMetric X) (k : ℕ) (ω : Tape X (n+1)) (m : ℕ)
  (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X)

local notation "G" => H D ω
local notation "V" => RouteTree.Vertex (H D ω)
local notation "Slot" => Fin (n+1) × V
local notation "T" => tree D ω m laws
local notation "B" => state D ω k (depth k) xs laws S

section Table

variable (x : X) (hS : S.Nonempty) (f : (H D ω).Vertex → ℝ)
  (hf : PriceLip (H D ω).dist f)
  (hk : Bounds k)

local notation "P" => RouteTree.rowPrices (H D ω) S hS x f hf (rho k)
  (And.intro (Bounds.discount hk) (Bounds.unit hk))
local notation "g" => RouteTree.rowExtension (H D ω) S hS f

private def tails (e : Slot) (i : Fin m) :=
  laws.slotTail (base D ω m) (index (G) e) i.val

private theorem table_eq {Ω : Type} [Fintype Ω] {u : Slot → ℝ}
    (c : ∀ e, RowCharge.Coupling Ω m (u e)) (a : Slot → Ω → ℕ)
    (ht : ∀ e i, (c e).tail (a e) i.val = tails D ω m laws e i)
    (y : V → O R n k → V → V → ℝ) (p : Slot → ℝ)
    (hp : ∀ e, p e = if (G).ht e.2 = e.1.val then
      ((B).routes e.2).reward (delta k) (g) (y e.2) else 0) :
    ChargeModulus.tableValue (P) (beta k) (T).mass (tails D ω m laws) p =
      liftValue (T) (B) (beta k) (delta k) (rho k) (g) y := by
  unfold ChargeModulus.tableValue
  rw [SampleContest.liftValue_slots D ω m laws (B) (beta k) (delta k) (rho k) (g) y
    (d := (P).disc) hp (fun e _ ↦ (G).rowPrices_disc S hS x f hf _ _ e)]
  have terms := (G).rowPrices_sum_term S hS x f hf (rho k) ⟨hk.discount, hk.unit⟩
    (T) rfl rfl rfl (beta k) c a
  have active (v : V) (hv : (G).ht v < n+1) (i : Fin m) :
      (T).tail v i = (c ((G).slot v)).tail (a ((G).slot v)) i.val := by
    rw [ht _ i]
    have hn := ((G).ne_root v).mpr hv
    simp only [tails, SeparateLaws.slotTail, index, RouteTree.slot_vertex,
      (G).slot_height hv, ↓reduceIte]
    exact (ite_eq_right (show v ≠ (base D ω m).root from hn)).symm
  have pad (e : Slot) (he : (G).ht e.2 ≠ e.1.val) (i : ℕ) (hi : i < m) :
      (c e).tail (a e) i = 0 := by
    refine (ht e ⟨i,hi⟩).trans ?_
    simp only [tails, index, ite_eq_right he, SeparateLaws.slotTail]
    exact ite_eq_left rfl
  have eq := terms active pad
  simp_rw [fun e ↦ ChargeModulus.term_fin (P) (beta k) e (c e) (a e)
    (tails D ω m laws e) (ht e)] at eq
  rw [eq]
  rfl

end Table

section Deletion

variable (r : R) (a : ℝ) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
  (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Bounds k) (hcard : Fintype.card X ≤ k)
  (hm : ∑ x, cap x ≤ m) (ha : 1 / (k : ℝ) ≤ a) (hS : S.Nonempty)
  {f : (H D ω).Vertex → ℝ} (hf : PriceLip (H D ω).dist f)

local notation "Old" => {j // j ≠ r}
local notation "A" => state D ω k (depth k) (fun j : Old ↦ xs (Subtype.val j)) (laws.delete r) S
local notation "T₀" => tree D ω m (laws.delete r)
local notation "g" => RouteTree.rowExtension (H D ω) S hS f

include hd hb hk hcard hm ha hf in
/-- One-row estimate at the largest extension, with a separate count law per vertex.
The tail cutoff only bounds the total capacity. -/
theorem at_extension
    {after : V → O R n k → V → V → ℝ} {before : V → O Old n k → V → V → ℝ}
    (hnew : LiftPlans (T) (B) after) (hold : LiftBest (T₀) (A) (delta k) (g) before) :
    liftValue (T) (B) (beta k) (delta k) (rho k) (g) after -
      liftValue (T₀) (A) (beta k) (delta k) (rho k) (g) before ≤
      -((G).support S).inf' (SampleLift.live (G) hS)
        (fun v ↦ f v + (G).dist ((G).leaf (xs r)) v / 2) +
      (laws.μ r).avg (SampleRow.charge D ω k (depth k) (xs r) a) +
      ChargeModulus.rate (beta k) * (∑ e : Slot, (4 : ℝ)^e.1.val) *
        √(laws.E (base D ω m)) := by
  let hρ := And.intro hk.discount hk.unit
  let b := SampleRow.row D ω k (depth k) (xs r) a hd hb hk.positive ha S hS f hf (rho k) hρ
  have hg : PriceLip (G).dist (g) :=
    (largestExtension_spec (G).dist_self (G).dist_tri hf (SampleLift.live (G) hS)).1
  obtain ⟨z,h₀,h₁⟩ := SampleContest.contests D ω m k xs laws S r hd hb
    (SampleRow.ref D ω k (xs r) a hd hb hk.positive ha) hk hcard hm hg hnew hold
  obtain ⟨c,pre,post,err⟩ := laws.rowCouplings (base D ω m) hm r b
    (index (G)) (visit (G))
  have coeff : RowCharge.Coefficients (beta k) (delta k) (SampleParameters.C k)
      b.W b.M (SampleTree.L k) := by
    have h := hk.row
    rw [SampleParameters.M_eq] at h
    exact h
  -- Both menus use the same level and reference law, so `offersAt` agrees with
  -- `b.newOffers` by definition even away from the occupied slots.
  have cmp := ChargeModulus.comparison_tails b (laws.μ r) c z coeff (T₀).mass err
    (tails D ω m (laws.delete r)) (tails D ω m laws)
    (fun e i ↦ pre e i.val) (fun e i ↦ post e i.val)
  have mass : (T).mass = (T₀).mass - 1 := laws.delete_mass (base D ω m) r
  have charge : b.charge (SampleTree.L k) = SampleRow.charge D ω k (depth k) (xs r) a :=
    funext (SampleRow.charge_eq D ω k (depth k) (xs r) a hd hb hk.positive ha S hS f hf
      (rho k) hρ)
  rw [← mass, charge] at cmp
  have newEq := table_eq D k ω m xs laws S (xs r) hS f hf hk c
    (fun e ↦ (c e).post) (fun e i ↦ post e i.val) after _ h₁
  have oldEq := table_eq D k ω m (fun j : Old ↦ xs j.val) (laws.delete r) S (xs r)
    hS f hf hk c (fun e ↦ (c e).pre) (fun e i ↦ pre e i.val) before _ h₀
  rw [← newEq, ← oldEq]
  exact cmp

end Deletion

end General

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} (D : SiteMetric X) (k : ℕ) (ω : Tape X (topLevel k+1)) (m : ℕ)
  (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X)

local notation "G" => H D ω
local notation "V" => RouteTree.Vertex (H D ω)
local notation "Slot" => Fin (topLevel k+1) × V
local notation "T" => tree D ω m laws
local notation "B" => state D ω k (depth k) xs laws S

variable (r : R) (a : ℝ) (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
  (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Bounds k) (hcard : Fintype.card X ≤ k)
  (hm : ∑ x, cap x ≤ m) (hr : Fintype.card R ≤ k^10)
  (ha : 1 / (k : ℝ) ≤ a) (hS : S.Nonempty)
  {f : (H D ω).Vertex → ℝ} (hf : PriceLip (H D ω).dist f)

local notation "Old" => {j // j ≠ r}
local notation "A" => state D ω k (depth k) (fun j : Old ↦ xs (Subtype.val j)) (laws.delete r) S
local notation "T₀" => tree D ω m (laws.delete r)
local notation "g" => RouteTree.rowExtension (H D ω) S hS f

include hd hb hk hcard hm hr ha hf in
/-- Moving to extended prices costs at most the explicit linear term in disagreement.
Choose an old optimizer without requiring a service site as input. -/
theorem from_feasible {after : V → O R (topLevel k) k → V → V → ℝ}
    (hnew : LiftPlans (T) (B) after) :
    ∃ before, LiftBest (T₀) (A) (delta k) (g) before ∧
      liftValue (T) (B) (beta k) (delta k) (rho k) f after -
        liftValue (T₀) (A) (beta k) (delta k) (rho k) (g) before ≤
        -((G).support S).inf' (SampleLift.live (G) hS)
          (fun v ↦ f v + (G).dist ((G).leaf (xs r)) v / 2) +
        (laws.μ r).avg (SampleRow.charge D ω k (depth k) (xs r) a) +
        ChargeModulus.rate (beta k) * (∑ e : Slot, (4 : ℝ)^e.1.val) *
          √(laws.E (base D ω m)) +
        SeparateLaws.liftFactor V (O R (topLevel k) k) (64/3 * (k : ℝ)^2) *
          laws.E (base D ω m) := by
  obtain ⟨_,_,_,u,hu,hlift⟩ := SampleLift.largest D m k (depth k) xs S ω laws
    hm hd hb hcard hr hS hk.lift hf hnew
  obtain ⟨v,hv⟩ := SampleLift.best D ω m k (depth k) (fun j : Old ↦ xs j.val)
    (laws.delete r) S (delta k) (g)
  refine ⟨v,hv,?_⟩
  have cmp := at_extension D k ω m xs laws S r a hd hb hk hcard hm ha hS hf hu.plans hv
  apply (sub_le_sub hlift le_rfl).trans
  rw [add_sub_right_comm]
  exact add_le_add cmp le_rfl

include hd hb hk hcard hm hr ha hf in
/-- A pure minimizing reply for arbitrary initial prices and feasible new routes.
The old optimizer uses the same live set and the restriction of every local law. -/
theorem reply {after : V → O R (topLevel k) k → V → V → ℝ}
    (hnew : LiftPlans (T) (B) after) :
    ∃ y ∈ S, (∀ z ∈ S, f ((G).leaf y) + (G).dist ((G).leaf (xs r)) ((G).leaf y) / 2 ≤
        f ((G).leaf z) + (G).dist ((G).leaf (xs r)) ((G).leaf z) / 2) ∧
    ∃ before, LiftBest (T₀) (A) (delta k) (g) before ∧
      liftValue (T) (B) (beta k) (delta k) (rho k) f after -
        liftValue (T₀) (A) (beta k) (delta k) (rho k) (g) before ≤
        -(f ((G).leaf y) + (G).dist ((G).leaf (xs r)) ((G).leaf y) / 2) +
        (laws.μ r).avg (SampleRow.charge D ω k (depth k) (xs r) a) +
        ChargeModulus.rate (beta k) * (∑ e : Slot, (4 : ℝ)^e.1.val) *
          √(laws.E (base D ω m)) +
        SeparateLaws.liftFactor V (O R (topLevel k) k) (64/3 * (k : ℝ)^2) *
          laws.E (base D ω m) := by
  let cost (v : V) := f v + (G).dist ((G).leaf (xs r)) v / 2
  obtain ⟨⟨y,hy⟩,hmin⟩ := (G).support_min S hS cost
  refine ⟨y.val,y.property,fun z hz ↦ hy.le.trans (hmin ⟨⟨z,hz⟩,rfl⟩),?_⟩
  obtain ⟨v,hv,cmp⟩ := from_feasible D k ω m xs laws S r a hd hb hk hcard hm hr ha hS hf hnew
  rw [← hy] at cmp
  exact ⟨v,hv,cmp⟩

end OnlineMetricMatching.PathAllocation.SampleDeletion
