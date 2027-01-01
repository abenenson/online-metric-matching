module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleContestCell

/-!
# Sampled contests on the rectangular row-charge index

Each nonroot vertex contributes at exactly one height. All other slots
retain the same menu but have zero reward. The slot sums thus recover
the terms in the lift value at the common prices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleContest
open Finset
open scoped Classical
open SampleMenu (O Local Ref lev)
open SampleTree (H depth)
open SampleParameters (Bounds C delta)
open SampleLift (state tree)
open OfferBudget (level level_pos)

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {cap : X → ℕ} {n : ℕ} (D : SiteMetric X) (ω : Tape X (n+1))
  (m k : ℕ) (xs : R → X) (laws : SeparateLaws cap (H D ω).cell R) (S : Finset X) (r : R)
  (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)
  (ref : ∀ i, Ref D ω i)

local notation "G" => H D ω
local notation "V" => RouteTree.Vertex (H D ω)
local notation "Old" => {j // j ≠ r}
local notation "A" => state D ω k (depth k) (fun j : Old ↦ xs (Subtype.val j)) (laws.delete r) S
local notation "B" => state D ω k (depth k) xs laws S
local notation "T" => tree D ω m laws
local notation "T₀" => tree D ω m (laws.delete r)

/-- Exact rewards for every slot, with the old optimizer evaluated at
the same prices as the new feasible plan. -/
theorem contests
    (hk : Bounds k) (hcard : Fintype.card X ≤ k) (hm : ∑ x, cap x ≤ m)
    {g : V → ℝ} (hg : PriceLip (G).dist g)
    {after : V → O R n k → V → V → ℝ} {before : V → O Old n k → V → V → ℝ}
    (hnew : LiftPlans (T) (B) after) (hold : LiftBest (T₀) (A) (delta k) g before) :
    ∃ z : ∀ e : Fin (n+1) × V,
        RowCharge.Contest (O Old n k) (Local n k) V V (V ⊕ X) (delta k) (C k)
          (level e.1) (offersAt D ω k xs laws r hd hb ref e),
      (∀ e, (z e).oldValue = if (G).ht e.2 = e.1.val then
        ((A).routes e.2).reward (delta k) g (before e.2) else 0) ∧
      (∀ e, (z e).newValue = if (G).ht e.2 = e.1.val then
        ((B).routes e.2).reward (delta k) g (after e.2) else 0) := by
  have slot (e : Fin (n+1) × V) :
      ∃ z : RowCharge.Contest (O Old n k) (Local n k) V V (V ⊕ X) (delta k) (C k)
          (level e.1) (offersAt D ω k xs laws r hd hb ref e),
        (z.oldValue = if (G).ht e.2 = e.1.val then
          ((A).routes e.2).reward (delta k) g (before e.2) else 0) ∧
        (z.newValue = if (G).ht e.2 = e.1.val then
          ((B).routes e.2).reward (delta k) g (after e.2) else 0) := by
    rcases e with ⟨i,v⟩
    dsimp only
    by_cases h : (G).ht v = i.val
    · have hv := h.trans_lt i.isLt
      have hi : i = ⟨_,hv⟩ := Fin.ext h.symm
      subst i
      simp only [↓reduceIte]
      exact active D ω m k xs laws S r hd hb ref hk hcard hm hg hnew hold v hv
    · simp only [h, ↓reduceIte]
      exact padding hk.row.code (level_pos i).le (supply_nn D ω k xs laws r hd hb ref (i,v))
  choose z old fresh using slot
  exact ⟨z,old,fresh⟩

omit [MetricSpace X] in
/-- Collapse a padded sum to the actual nonroot edges. The root has
height n+1 and therefore cannot contribute. -/
theorem sum_slots {p : Fin (n+1) × V → ℝ} {u : V → ℝ}
    (h : ∀ e, p e = if (G).ht e.2 = e.1.val then u e.2 else 0) :
    ∑ e, p e = ∑ v ∈ (T).edges, u v := by
  have edges : (T).edges = univ.filter (fun v ↦ (G).ht v < n+1) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact (G).mem_edges
  rw [Fintype.sum_prod_type, sum_comm, edges, sum_filter]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hv : (G).ht v < n+1
  · rw [ite_eq_left hv, sum_eq_single_of_mem (⟨_,hv⟩ : Fin (n+1)) (mem_univ _)]
    · exact (h _).trans (ite_eq_left rfl)
    · intro i _ hn
      exact (h _).trans (ite_eq_right fun he ↦ hn (Fin.ext he.symm))
  · rw [ite_eq_right hv]
    exact sum_eq_zero fun i _ ↦ (h _).trans (ite_eq_right fun he ↦ hv (he.trans_lt i.isLt))

omit [MetricSpace X] in
/-- Weights such as discounts need only agree at the occupied slots. -/
theorem sum_weighted {p d : Fin (n+1) × V → ℝ} {u w : V → ℝ}
    (h : ∀ e, p e = if (G).ht e.2 = e.1.val then u e.2 else 0)
    (hw : ∀ e, (G).ht e.2 = e.1.val → d e = w e.2) :
    ∑ e, d e * p e = ∑ v ∈ (T).edges, w v * u v := by
  apply sum_slots D ω m laws
  intro e
  rw [h]
  by_cases he : (G).ht e.2 = e.1.val
  · simp only [he, ↓reduceIte, hw e he]
  · simp [he]

omit [MetricSpace X] in
/-- Apply this identity on either side of deletion. The slot reward
can be the old or new value from `contests`. -/
theorem liftValue_slots {U I : Type} [Fintype U] [Fintype I] (P : LiftState V U I)
    (β δ ρ : ℝ) (g : V → ℝ) (y : V → U → V → V → ℝ)
    {p d : Fin (n+1) × V → ℝ}
    (hp : ∀ e, p e = if (G).ht e.2 = e.1.val then
      (P.routes e.2).reward δ g (y e.2) else 0)
    (hd : ∀ e, (G).ht e.2 = e.1.val → d e = ρ ^ P.count e.2) :
    liftValue (T) P β δ ρ g y =
      (T).mass * g (T).root + (∑ v ∈ (T).edges, (T).term β (ρ ^ P.count v) g v) +
        ∑ e, 8 * β * d e * p e := by
  rw [liftValue, sum_add_distrib, ← add_assoc]
  congr 1
  exact (sum_weighted D ω m laws (d := fun e ↦ 8 * β * d e)
    (w := fun v ↦ 8 * β * ρ ^ P.count v)
    (u := fun v ↦ (P.routes v).reward δ g (y v)) hp
    (fun e he ↦ congrArg (8 * β * ·) (hd e he))).symm

end OnlineMetricMatching.PathAllocation.SampleContest
