module

public import OnlineMetricMatching.PathAllocation.Laws.SeparateLaws

/-!
# Coverage under separate laws

First pack using one cell's own law. Its offers and rooms incur only
additive errors relative to the actual caps. A generic matrix trimming
inequality then gives a feasible comparator for the saturation argument.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

namespace SeparateLaws

variable {cap : X → ℕ} {cell : V → X → Prop} (D : SeparateLaws cap cell R)
  (T : LiftTree V (Fin n))

variable {C O I : Type}

/-- Offer capacity used in the objective, computed from the global row. -/
def supply (F : Offers X R O V) (o : O) :=
  2 * F.weight o * (D.μ (F.row o)).avg (fun x ↦ mark (F.event o x))

theorem supply_nn (F : Offers X R O V) (o : O) : 0 ≤ D.supply F o :=
  mul_nonneg (mul_nonneg (by norm_num) (F.nonneg o))
    (sum_nonneg fun x _ ↦ mul_nonneg ((D.μ (F.row o)).nn x) (mark_nn (F.event o x)))

theorem supply_le (F : Offers X R O V) (o : O) : D.supply F o ≤ 2 * F.weight o := by
  apply mul_le_of_le_one_right (mul_nonneg (by norm_num) (F.nonneg o))
  apply le_trans _ (D.μ (F.row o)).total.le
  exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right ((D.μ (F.row o)).nn x)
    (show mark (F.event o x) ≤ 1 by unfold mark; split <;> simp)

variable [Fintype V]

theorem supply_error {v : V} (hv : v ∈ T.edges) (F : Offers X R O V)
    (o : O) (hw : F.weight o ≤ 1) :
    |(D.single v).supply F o - D.supply F o| ≤ 2 * D.E T := by
  let r := F.row o
  change |2 * F.weight o * D.localProb v r (F.event o) -
    2 * F.weight o * (D.μ r).avg (fun x ↦ mark (F.event o x))| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (F.nonneg o))]
  exact mul_le_mul (by linarith only [hw]) (D.event_error T hv r _) (abs_nonneg _) (by norm_num)

variable [Fintype O]

/-- A witness before trimming, at the actual local caps. Tag containment
permits an empty tag at vertices other than the designated terminals. -/
theorem local_coverage [MetricSpace X] (hn : ∑ x, cap x ≤ n)
    (v : V) (data : CellData X C) (tag : X → V → Prop) (x : R → X)
    (F : Offers X R O V) {diam : ℝ} (same : data.v = cell v)
    (inside : ∀ z t, tag z t → cell t z)
    (menu : data.Menu tag x F) (mesh : data.Mesh R diam) :
    ∃ y, CoverageFeasible F.ok ((D.single v).supply F)
      (fun t ↦ (D.single v).roomFor (cell t)) y ∧
      (D.tree T).variation v ≤ allocated y := by
  let L := D.law v
  obtain ⟨y,hy,hV⟩ := data.coverage tag x F menu mesh (fun z ↦ cap z) L.P L.A L.feasible
  refine ⟨y,⟨hy.nonneg,hy.support,?_,?_⟩,?_⟩
  · intro o
    have h := hy.row o
    rw [L.event] at h
    exact h
  · intro t
    apply (hy.col t).trans
    apply le_trans _ ((D.single v).roomFor_mono v (a := fun z ↦ tag z t)
      (fun z ↦ inside z t))
    exact ((D.single v).roomFor_avg v _).symm.le
  · rw [same] at hV
    rw [D.variation T hn]
    exact hV

/-- Coverage with local caps, expressed using the eligible graph of the lift.
Only positive excess of a cap needs to be bounded. -/
def Perturbed (A : LiftState V O I) : Prop :=
  ∀ v ∈ T.edges, ∃ s q y, CoverageFeasible (A.routes v).edge s q y ∧
    (D.tree T).variation v ≤ allocated y ∧
    (∀ o, s o - (A.routes v).cap o ≤ 2 * D.E T) ∧
    (∀ t, q t - (D.tree T).mean t ≤ 2 * D.E T)

theorem perturbed [MetricSpace X] (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (A : LiftState V O I) (data : V → CellData X C)
    (tag : V → X → V → Prop) (x : R → X) (F : V → Offers X R O V) (diam : ℝ)
    (same : ∀ v ∈ T.edges, (data v).v = cell v)
    (inside : ∀ v ∈ T.edges, ∀ z t, tag v z t → cell t z)
    (menu : ∀ v ∈ T.edges, (data v).Menu (tag v) x (F v))
    (mesh : ∀ v ∈ T.edges, (data v).Mesh R diam)
    (weight : ∀ v ∈ T.edges, ∀ o, (F v).weight o ≤ 1)
    (eligible : ∀ v ∈ T.edges, ∀ o t, (F v).ok o t → (A.routes v).edge o t)
    (caps : ∀ v ∈ T.edges, ∀ o, D.supply (F v) o ≤ (A.routes v).cap o) :
    D.Perturbed T A := by
  intro v hv
  obtain ⟨y,hy,hV⟩ := D.local_coverage T hn v (data v) (tag v) x (F v)
    (same v hv) (inside v hv) (menu v hv) (mesh v hv)
  refine ⟨_,_,y,⟨hy.nonneg,fun o t ht ↦ hy.support o t (mt (eligible v hv o t) ht),
    hy.row,hy.col⟩,hV,?_,?_⟩
  · intro o
    exact (sub_le_sub_left (caps v hv o) _).trans
      (abs_le.mp (D.supply_error T hv (F v) o (weight v hv o))).2
  exact fun t ↦ (abs_le.mp (D.terminal_error T hn root hv t)).2

/-- Generic repair input. The sum of the positive cap excesses pays for
all deleted mass. There is no count, tree or variation in this contract. -/
def Trim (O V : Type) [Fintype O] [Fintype V] : Prop :=
  ∀ {edge : O → V → Prop} {s s' : O → ℝ} {q q' : V → ℝ} {x : O → V → ℝ},
    CoverageFeasible edge s q x → (∀ o, 0 ≤ s' o) → (∀ t, 0 ≤ q' t) →
    ∃ y, CoverageFeasible edge s' q' y ∧ y ≤ x ∧
      allocated x - allocated y ≤ (∑ o, max (s o - s' o) 0) + ∑ t, max (q t - q' t) 0

/-- Half the worst-case trimming loss for one cell. -/
def allowance (O : Type) [Fintype O] := (Fintype.card O + (Fintype.card V : ℝ)) * D.E T

variable {D T} {A : LiftState V O I}

theorem Perturbed.trimmed (h : D.Perturbed T A) (trim : Trim O V)
    {v : V} (hv : v ∈ T.edges) (hc : ∀ o, 0 ≤ (A.routes v).cap o) :
    ∃ y, Feasible (A.routes v).edge (A.routes v).cap (D.tree T).mean y ∧
      (D.tree T).variation v - 2 * D.allowance T O ≤ allocated y := by
  obtain ⟨s,q,x,hx,hV,hs,hq⟩ := h v hv
  obtain ⟨y,hy,_,hl⟩ := trim hx hc (D.mean_nonneg T)
  refine ⟨y,⟨hy.nonneg,hy.support,hy.row,hy.col⟩,?_⟩
  have nn : 0 ≤ 2 * D.E T := mul_nonneg (by norm_num) (D.E_nonneg T)
  have hsum := hl.trans (add_le_add
    (sum_le_sum fun o _ ↦ max_le (hs o) nn)
    (sum_le_sum fun t _ ↦ max_le (hq t) nn))
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold allowance
  linarith only [hV,hsum]

/-- Every maximizing plan gets the required half-variation guarantee up
to the explicit loss. Feasibility itself ensures nonnegative offer caps. -/
theorem Perturbed.half [Fintype I] {J : ℕ} {β δ ρ : ℝ} {f : V → ℝ}
    {z : V → O → V → V → ℝ} (h : D.Perturbed T A) (trim : Trim O V)
    (data : LiftData (D.tree T) A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) (hz : LiftBest (D.tree T) A δ f z) (v : V) (hv : v ∈ T.edges) :
    (D.tree T).variation v / 2 - D.allowance T O ≤ allocated (collapse (z v)) := by
  have hc (o : O) := (sum_nonneg fun t _ ↦ (hz v hv).1.feasible.nonneg o t).trans
    ((hz v hv).1.feasible.offer o)
  have hal := LiftRoutes.half (data.routes v hv) p.delta p.lt_one (data.fits hf hv)
    (hz v hv) (h.trimmed trim hv hc)
  linarith only [hal]

end SeparateLaws
end OnlineMetricMatching.PathAllocation
