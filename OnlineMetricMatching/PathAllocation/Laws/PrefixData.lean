module

public import OnlineMetricMatching.PathAllocation.Laws.BranchLaw
public import OnlineMetricMatching.PathAllocation.Lift.Lift
public import OnlineMetricMatching.PathAllocation.Charge.RowCharge

/-!
# A family of local prefix laws

Only the row marginals are shared. Each vertex supplies its own count law.
`PrefixData.tree` retains the geometry, replacing the mass and the padded tails.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

/-- One local realization per cell, coupled only through the common marginals. -/
structure PrefixData (cap : X → ℕ) (cell : V → X → Prop) (R : Type) [Fintype R] where
  law : V → LocalLaw cap R
  μ : R → X → ℝ
  common : ∀ v, (law v).marginal = μ

theorem cellCap_le (cap : X → ℕ) (v : X → Prop) : cellCap cap v ≤ ∑ x, cap x := by
  apply sum_le_sum
  intro x _
  split <;> simp

namespace Law

theorem tail_zero {m : ℕ} (P : Law (Fin (m+1))) {k : ℕ} (h : m ≤ k) : P.tail k = 0 := by
  have he (i : Fin (m+1)) : mark (k < i.val) = 0 := mark_false (by omega)
  simp only [tail, he, const]

theorem tail_mem {m : ℕ} (P : Law (Fin (m+1))) (k : ℕ) : P.tail k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg (s := univ) fun i _ ↦ mul_nonneg (P.nn i) (mark_nn (k < i.val)),
    (P.mono (f := fun i ↦ mark (k < i.val)) (g := fun _ ↦ 1) (fun i ↦ by unfold mark; split <;> simp)).trans_eq (P.const 1)⟩

theorem sum_padded {m : ℕ} (P : Law (Fin (m+1))) (hm : m ≤ n)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i : Fin n, f (P.tail i.val) = ∑ k ∈ range m, f (P.tail k) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (P.tail k))]
  symm
  apply sum_subset (range_mono hm)
  intro k _ hk
  rw [P.tail_zero (le_of_not_gt (mt mem_range.mpr hk)), hf]

end Law

namespace PrefixData

variable {cap : X → ℕ} {cell : V → X → Prop} (D : PrefixData cap cell R)
  (T : LiftTree V (Fin n))

/-- Realize linear tables independently. The specified marginals survive the choice. -/
theorem of_branches (μ : R → X → ℝ)
    (p : ∀ v, Law (Fin (cellCap cap (cell v) + 1)))
    (M : ∀ v, Fin (cellCap cap (cell v) + 1) → R → X → ℝ)
    (hb : ∀ v, BranchLaw cap (cell v) (p v) (M v))
    (hm : ∀ v r x, ∑ b, M v b r x = μ r x) :
    ∃ D : PrefixData cap cell R, D.μ = μ ∧
      ∀ v, (D.law v).countLaw (cell v) = p v ∧ (D.law v).joint (cell v) = M v := by
  choose L hp hj hμ using fun v ↦ (branchLaw_iff μ).mp ⟨hb v, hm v⟩
  exact ⟨⟨L,μ,hμ⟩, rfl, fun v ↦ ⟨hp v,hj v⟩⟩

/-- Common row probabilities as a row-charge law. A vertex witnesses normalization. -/
def rowLaw (v : V) (r : R) : RowCharge.Law X where
  mass := D.μ r
  nn x := by
    rw [← D.common v]
    exact sum_nonneg fun i _ ↦ mul_nonneg ((D.law v).P.nn i) (mark_nn _)
  total := by
    rw [← D.common v]
    exact ((D.law v).P.image (fun i ↦ (D.law v).A i r)).total

/-- Unused expected capacity at one site. -/
def slack (x : X) := (cap x : ℝ) - ∑ r, D.μ r x

/-- Expected remaining capacity of an arbitrary set of sites. -/
def roomFor (s : X → Prop) := ∑ x, D.slack x * mark (s x)

omit [Fintype X] in
theorem slack_nonneg (v : V) (x : X) : 0 ≤ D.slack x := by
  unfold slack
  rw [← D.common v]
  apply sub_nonneg.mpr
  simp only [LocalLaw.marginal, ← Law.commute]
  exact ((D.law v).P.mono (fun i ↦ (D.law v).feasible i x)).trans_eq
    ((D.law v).P.const _)

theorem roomFor_eq (s : X → Prop) :
    D.roomFor s = (cellCap cap s : ℝ) - ∑ r, ∑ x, D.μ r x * mark (s x) := by
  simp only [roomFor, slack, sub_mul, sum_sub_distrib, sum_mul, cellCap_cast]
  rw [sum_comm (f := fun x r ↦ D.μ r x * mark (s x))]

theorem roomFor_avg (v : V) (s : X → Prop) :
    D.roomFor s = (D.law v).P.avg
      (fun i ↦ remaining s (fun x ↦ cap x) ((D.law v).A i)) := by
  rw [roomFor_eq, LocalLaw.mean_room, D.common]

/-- Each tail is zero beyond the capacity of its own cell. -/
def tails (v : V) := ((D.law v).countLaw (cell v)).tail

def tree : LiftTree V (Fin n) :=
  { T with tail := fun v k ↦ D.tails v k.val,
           mass := (↑(∑ x, cap x) : ℝ) - Fintype.card R }

theorem padded (v : V) (k : Fin n) (hk : cellCap cap (cell v) ≤ k.val) :
    (D.tree T).tail v k = 0 := Law.tail_zero _ hk

theorem mass_eq (v : V) : (D.tree T).mass = ∑ x, D.slack x := by
  unfold slack
  rw [sum_sub_distrib, sum_comm (f := fun x r ↦ D.μ r x)]
  have h (r : R) : ∑ x, D.μ r x = 1 := (D.rowLaw v r).total
  simp [tree,h]

theorem sum_tail (hn : ∑ x, cap x ≤ n) (v : V) :
    ∑ k, (D.tree T).tail v k = D.roomFor (cell v) := by
  rw [D.roomFor_avg v, LocalLaw.mean_tail]
  exact Law.sum_padded _ ((cellCap_le _ _).trans hn) id rfl

theorem mean (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (v : V) :
    (D.tree T).mean v = D.roomFor (cell v) := by
  unfold LiftTree.mean
  split
  · next h =>
      change v = T.root at h
      subst v
      rw [D.mass_eq T T.root]
      simp [roomFor, root]
  exact D.sum_tail T hn v

theorem variation (hn : ∑ x, cap x ≤ n) (v : V) :
    (D.tree T).variation v =
      (D.law v).P.variation (fun i ↦ remaining (cell v) (fun x ↦ cap x) ((D.law v).A i)) := by
  rw [LocalLaw.variation_tail]
  exact Law.sum_padded _ ((cellCap_le _ _).trans hn) (fun t ↦ t * (1-t)) (by simp)

/-- Geometry need not supply any facts about probabilities or mass. -/
theorem valid [Fintype V] (self : ∀ x, T.dist x x = 0)
    (tri : ∀ x y z, T.dist x z ≤ T.dist x y + T.dist y z)
    (symm : ∀ x y, T.dist x y = T.dist y x)
    (pos : ∀ v ∈ T.edges, 0 < T.len v)
    (bound : ∀ v ∈ T.edges, T.dist v (T.parent v) ≤ T.len v) :
    (D.tree T).Valid := by
  refine ⟨self, tri, symm, pos, bound, fun _ _ k ↦ Law.tail_mem _ k.val, ?_⟩
  rw [D.mass_eq T T.root]
  exact sum_nonneg fun x _ ↦ D.slack_nonneg T.root x

/-- Pointwise disjoint containment suffices, including the empty child family. -/
theorem childBalance [Fintype V] (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (part : ∀ w x, ∑ v ∈ T.edges with T.parent v = w, mark (cell v x) ≤ mark (cell w x)) :
    ChildBalance (D.tree T) 0 := by
  intro w
  simp only [D.mean T hn root, roomFor, Pi.zero_apply, add_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (part w x) (D.slack_nonneg w x)

end PrefixData
end OnlineMetricMatching.PathAllocation
