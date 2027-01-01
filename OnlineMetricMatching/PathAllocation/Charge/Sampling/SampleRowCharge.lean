module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowSlots

/-!
# A charge independent of available sites and prices

For each level, encode a vertex and a refined name into the same ambient
type. On that level their codes agree, so the normalized mixture and the
separation cost can both be evaluated directly on refined names.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRow

open Finset
open scoped Classical BigOperators
open SampleTree (H)
open SampleMenu (B Choice bins lo)
open ReferenceCost (names mem_names)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
    (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (R : ℝ)

open RowCharge (referenceLaw xi binLoss)
open ReferenceCost (cut)

def refinedHit (i : Fin (n+1)) (j : ℕ) :=
  names (dist x) (D.refined ω i) (R * 2^j)

theorem refined_eq (i : Fin (n+1)) (y : X) :
    referenceLaw (hit D ω x R i) (last k) ((H D ω).node i.val y) =
      referenceLaw (refinedHit D ω x R i) (last k) (D.refined ω i y) := by
  let a : (H D ω).Vertex ↪ ℕ × Option (Fin (n+1) → X) :=
    ⟨fun v ↦ v.val, fun _ _ h ↦ Subtype.ext h⟩
  let b : (Fin (n+1) → X) ↪ ℕ × Option (Fin (n+1) → X) :=
    ⟨fun z ↦ (i.val,some z), fun _ _ h ↦ Option.some.inj (congrArg Prod.snd h)⟩
  have he (z : X) : a ((H D ω).node i.val z) = b (D.refined ω i z) := by
    change ((H D ω).node i.val z).val = (i.val, some (D.refined ω i z))
    simp [RouteTree.node, RouteTree.label, i.isLt, SampleTree.H]
  rw [← ReferenceCost.reference_map a, ← ReferenceCost.reference_map b (refinedHit D ω x R i)]
  simp only [hit, refinedHit, ← ReferenceCost.names_map, he]

omit [MetricSpace X] in
private theorem cut_node (i : Fin (n+1)) (y : X) :
    cut ((H D ω).node i.val x) ((H D ω).node i.val y) =
      cut (D.refined ω i x) (D.refined ω i y) := by
  have he : (H D ω).node i.val y = (H D ω).node i.val x ↔
      D.refined ω i y = D.refined ω i x := (H D ω).node_eq i.isLt y x
  by_cases h : D.refined ω i y = D.refined ω i x <;> simp [cut, he, h]

def treePart (y : X) :=
  ∑ i : Fin (n+1), (4:ℝ)^i.val * (cut (D.refined ω i x) (D.refined ω i y) +
    2 * RowCharge.loss (referenceLaw (refinedHit D ω x R i) (last k) (D.refined ω i y)))

/-- Sum of the actual budgets times weights at the given lower endpoint. -/
def F (a : B k) :=
  OfferBudget.F (SampleTree.budgetTape D (n+1)) x (SampleTree.exponents k) J
    (SampleTree.K k) (lo a) ω

def binPart (y : X) :=
  (∑ a : B k, xi (lo a) R * F D ω k J x a) +
    binLoss (F D ω k J x) (fun a ↦ xi (lo a) R) (bins k x y)

/-- Charge for a fixed request, mark and destination on a sampled tree. -/
def charge (y : X) :=
  (SampleTree.L k : ℝ)^10 * (treePart D ω k x R y + binPart D ω k J x R y)

section

variable [Nonempty X]
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R) (S : Finset X) (hS : S.Nonempty)
    (f : (H D ω).Vertex → ℝ) (hf : PriceLip (H D ω).dist f) (ρ : ℝ)
    (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1)

local notation "b₀" => row D ω k J x R hd hb hk hR S hS f hf ρ hρ

theorem F_eq : (b₀).F = F D ω k J x :=
  funext (SampleMenu.lev_F D ω k J x hd hb (ref D ω k x R hd hb hk hR))

theorem tree_eq (y : X) :
    (b₀).P.d x y + 2 * (b₀).pathLoss y = treePart D ω k x R y := by
  change (b₀).P.d (b₀).P.x y + _ = _
  rw [ReferenceCost.distance_eq, RowCharge.Row.pathLoss, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change (4:ℝ)^i.val * cut ((H D ω).node i.val x) ((H D ω).node i.val y) +
    2 * ((4:ℝ)^i.val * RowCharge.loss (referenceLaw (hit D ω x R i) (last k)
      ((H D ω).node i.val y))) = _
  rw [cut_node, refined_eq]
  ring

theorem charge_eq (y : X) :
    (b₀).charge (SampleTree.L k) y = charge D ω k J x R y := by
  rw [RowCharge.Row.charge, F_eq, charge, ← tree_eq D ω k J x R hd hb hk hR S hS f hf ρ hρ,
    binPart, ← add_assoc]
  rfl

end

variable (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R)

include hd hb hk hR in
theorem charge_nonneg (y : X) : 0 ≤ charge D ω k J x R y := by
  have : Nonempty X := ⟨x⟩
  have hf : PriceLip (H D ω).dist (fun _ ↦ 0) :=
    fun a b ↦ by simpa using (H D ω).dist_nonneg a b
  rw [← charge_eq D ω k J x R hd hb hk hR univ univ_nonempty _ hf 1 (by norm_num)]
  exact RowCharge.Row.charge_nonneg _ _ _

end OnlineMetricMatching.PathAllocation.SampleRow
