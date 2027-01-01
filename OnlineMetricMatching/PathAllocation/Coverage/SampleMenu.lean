module

public import OnlineMetricMatching.PathAllocation.Coverage.SampleMenuCoverage

/-! One event table for row charges and local coverage. The probabilities can be
computed from a different row law at each vertex. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleMenu
open Finset
open scoped Classical BigOperators
open SampleTree (H K budgetTape exponents cellData)
open OfferBudget (level level_pos dyad dyad_pos below radii nearWeight farWeight splitAt)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
  (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (i : Fin (n+1))

variable {R : Type} (xs : R → X) (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1)

variable (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)

/-- The probability computed from the membership test agrees with the row bill.
At home a crossing is a complement and a bin needs no cell restriction. -/
theorem event_probability (μ : RowCharge.Law X) (ref : Ref D ω ⟨_,hv⟩) (o : Local n k) :
    (∑ y, μ.mass y * mark (event D ω k x v o y)) =
      ((lev D ω k J x ⟨_,hv⟩ hd hb ref).offers μ v).prob o := by
  let : DecidableEq (H D ω).Vertex := fun a b => Classical.propDecidable (a = b)
  let f := (H D ω).node ((H D ω).ht v)
  have hc (y : X) : (H D ω).cell v y ↔ f y = v := (H D ω).above_leaf v y
  rcases o with u | ⟨a,c⟩
  · change _ = if v = f x then 1 - μ.prob f v else μ.prob f v
    by_cases h : v = f x
    · rw [ite_eq_left h, RowCharge.Law.prob, RowCharge.Law.avg, ← μ.total, ← sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      by_cases hy : f y = v <;> simp [event, hc, h.symm, hy, mark, μ.total]
    · rw [ite_eq_right h, RowCharge.Law.prob, RowCharge.Law.avg]
      apply sum_congr rfl
      intro y _
      simp [event, hc, Ne.symm h, mark]
  · change _ = if v = f x then μ.bin (bins k x) a
      else μ.prob (fun y => (f y, bins k x y)) (v, some a)
    by_cases h : v = f x
    · rw [ite_eq_left h]
      simp [RowCharge.Law.bin, RowCharge.Law.prob, RowCharge.Law.avg, event, hc, h.symm, mark]
    · rw [ite_eq_right h]
      simp [RowCharge.Law.prob, RowCharge.Law.avg, event, hc, Ne.symm h, mark, and_comm]

theorem offer_level (μ : RowCharge.Law X) (ref : Ref D ω ⟨_,hv⟩) (o : O R n k) :
    let F := offers D ω k J xs v hv
    let A := (lev D ω k J (xs o.1) ⟨_,hv⟩ hd hb ref).offers μ v
    F.weight o = A.weight o.2 ∧ F.budget o = A.budget o.2 ∧
      (∑ y, μ.mass y * mark (F.event o y)) = A.prob o.2 :=
  ⟨rfl,rfl,event_probability D ω k J (xs o.1) v hv hd hb μ ref o.2⟩

def supply (μ : R → RowCharge.Law X) (o : O R n k) :=
  let F := offers D ω k J xs v hv
  2 * F.weight o * ∑ y, (μ (F.row o)).mass y * mark (F.event o y)

theorem supply_le (μ : R → RowCharge.Law X) (o : O R n k) :
    supply D ω k J xs v hv μ o ≤ 2 * (offers D ω k J xs v hv).weight o := by
  let F := offers D ω k J xs v hv
  apply mul_le_of_le_one_right (mul_nonneg (by norm_num) (F.nonneg o))
  apply le_trans _ (μ (F.row o)).total.le
  apply sum_le_sum
  intro y _
  exact mul_le_of_le_one_right ((μ (F.row o)).nn y) (by unfold mark; split <;> simp)

/-- The root has no offers. The table at each other vertex is evaluated with
the row laws supplied for that vertex. -/
def treeOffersBy (μ : (H D ω).Vertex → R → RowCharge.Law X) :
    (H D ω).Offers (O R n k) where
  edge w o t := if hw : (H D ω).ht w < n+1 then (offers D ω k J xs w hw).ok o t else False
  cap w o := if hw : (H D ω).ht w < n+1 then supply D ω k J xs w hw (μ w) o else 0
  weight w o := if hw : (H D ω).ht w < n+1 then (offers D ω k J xs w hw).weight o else 0

theorem factsBy (μ : (H D ω).Vertex → R → RowCharge.Law X) :
    (H D ω).OfferFacts J (treeOffersBy D ω k J xs μ) where
  cap w hw o := by
    simp only [treeOffersBy, hw, ↓reduceDIte]
    exact supply_le D ω k J xs w hw (μ w) o
  target w hw o t he := by
    simp only [treeOffersBy, hw, ↓reduceDIte] at he
    exact offer_target D ω k J xs w hw he

def treeOffers (μ : R → RowCharge.Law X) := treeOffersBy D ω k J xs (fun _ => μ)

theorem facts (μ : R → RowCharge.Law X) :
    (H D ω).OfferFacts J (treeOffers D ω k J xs μ) :=
  factsBy D ω k J xs (fun _ => μ)

theorem tree_edge (μ : R → RowCharge.Law X) (o : O R n k) (t : (H D ω).Vertex) :
    (treeOffers D ω k J xs μ).edge v o t ↔ (offers D ω k J xs v hv).ok o t := by
  simp only [treeOffers, treeOffersBy, hv, ↓reduceDIte]

theorem tree_weight (μ : R → RowCharge.Law X) (o : O R n k) :
    (treeOffers D ω k J xs μ).weight v o = (offers D ω k J xs v hv).weight o := by
  simp only [treeOffers, treeOffersBy, hv, ↓reduceDIte]

theorem supply_eq (μ : R → RowCharge.Law X) (o : O R n k) :
    let F := offers D ω k J xs v hv
    (treeOffers D ω k J xs μ).cap v o =
      2 * F.weight o * ∑ y, (μ (F.row o)).mass y * mark (F.event o y) := by
  simp only [treeOffers, treeOffersBy, hv, ↓reduceDIte, supply]

theorem level_cap (μ : R → RowCharge.Law X) (ref : Ref D ω ⟨_,hv⟩) (o : O R n k) :
    let A := (lev D ω k J (xs o.1) ⟨_,hv⟩ hd hb ref).offers (μ o.1) v
    (treeOffers D ω k J xs μ).cap v o = 2 * A.weight o.2 * A.prob o.2 := by
  rw [supply_eq D ω k J xs v hv]
  exact congrArg (2 * (offers D ω k J xs v hv).weight o * ·)
    (event_probability D ω k J (xs o.1) v hv hd hb (μ o.1) ref o.2)

variable [Fintype R] {cap : X → ℕ}

def localRows (P : LocalLaw cap R) (r : R) : RowCharge.Law X where
  mass := P.marginal r
  nn _ := sum_nonneg fun i _ => mul_nonneg (P.P.nn i) (mark_nn _)
  total := (P.P.image (fun i => P.A i r)).total

/-- This is the supply in LocalLaw.padded_coverage, even for unrelated laws. -/
theorem local_supply (P : (H D ω).Vertex → LocalLaw cap R) (o : O R n k) :
    let F := offers D ω k J xs v hv
    (treeOffersBy D ω k J xs (fun w => localRows (P w))).cap v o =
      2 * F.weight o * ∑ y, (P v).marginal (F.row o) y * mark (F.event o y) := by
  simp only [treeOffersBy, hv, ↓reduceDIte, supply, localRows]

include hv hd hb in
/-- In the coverage comparison, both event caps and terminal rooms come from
the single law at v. No relation between laws at distinct cells is used. -/
theorem local_coverage [Nonempty X] (hk : Fintype.card X ≤ k) (hr : Fintype.card R ≤ k^10)
    (P : (H D ω).Vertex → LocalLaw cap R) {m : ℕ}
    (hm : cellCap cap ((H D ω).cell v) ≤ m) :
    let T := treeOffersBy D ω k J xs (fun w => localRows (P w))
    ∃ y, Feasible (T.edge v) (T.cap v)
      (fun t => (cellCap cap (fun z => tag D ω J v z t) : ℝ) -
        ∑ r, ∑ z, (P v).marginal r z * mark (tag D ω J v z t)) y ∧
      ∑ j : Fin m, (P v).paddedTail ((H D ω).cell v) m j *
        (1 - (P v).paddedTail ((H D ω).cell v) m j) ≤ allocated y := by
  dsimp only
  have e : (treeOffersBy D ω k J xs (fun w => localRows (P w))).edge v =
      (offers D ω k J xs v hv).ok := by
    funext o t
    simp only [treeOffersBy, hv, ↓reduceDIte]
  rw [e, funext (local_supply D ω k J xs v hv P)]
  exact (P v).padded_coverage (cellData D ω k J v hv) hm (tag D ω J v) xs
    (offers D ω k J xs v hv) (menu D ω k J xs v hv hd hb)
    (SampleTree.mesh D ω k J v hv hd hb hk hr)

include hd in
/-- Bound for the actual distance-offer array, before choosing a destination. -/
theorem expected_total_budget [DecidableEq X] (hk : Fintype.card X ≤ k) (a : B k) :
    (𝔼 w : Tape X (topLevel k+1), ∑ i, ∑ c,
      weight D w k (SampleTree.depth k) x i a c * budget D w k (SampleTree.depth k) x i a c) ≤
      160000 * (320/3) * K k * (SampleTree.L k : ℝ)^2 * lo a := by
  simp_rw [total_budget]
  exact SampleTree.expected_budget_ceil D hd hk x (lo_pos a)

end OnlineMetricMatching.PathAllocation.SampleMenu
