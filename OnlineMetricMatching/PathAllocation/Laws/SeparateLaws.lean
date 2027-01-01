module

public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataCoverage
public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataCoupling

/-!
# Different assignment laws at different vertices

The global row vectors need not respect capacities. Compare cell means to
signed global room only where the child partition is exact. At leaves use
nonnegativity of the actual mean. The root law may duplicate any local law.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

/-- Each vertex has its own law and its own finite sample space. -/
structure SeparateLaws (cap : X → ℕ) (cell : V → X → Prop) (R : Type) [Fintype R] where
  law : V → LocalLaw cap R
  μ : R → RowCharge.Law X

namespace SeparateLaws

variable {cap : X → ℕ} {cell : V → X → Prop} (D : SeparateLaws cap cell R)
  (T : LiftTree V (Fin n))

/-- Use a single vertex's distribution for an exact local calculation. -/
def single (v : V) : PrefixData cap cell R :=
  ⟨fun _ ↦ D.law v, (D.law v).marginal, fun _ ↦ rfl⟩

/-- Row probability table for the local law. -/
def ν (v : V) (r : R) := (D.single v).rowLaw v r

/-- The true probability for a local event. -/
def localProb (v : V) (r : R) (s : X → Prop) := (D.ν v r).avg (fun x ↦ mark (s x))

def tails (v : V) := (D.single v).tails v

/-- Geometry with the vertex's own padded count tails and deterministic total. -/
def tree : LiftTree V (Fin n) :=
  { T with tail := fun v k ↦ D.tails v k.val,
           mass := (↑(∑ x, cap x) : ℝ) - Fintype.card R }

theorem padded (v : V) (k : Fin n) (hk : cellCap cap (cell v) ≤ k.val) :
    (D.tree T).tail v k = 0 := (D.single v).padded T v k hk

theorem mean (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (v : V) :
    (D.tree T).mean v = (D.single v).roomFor (cell v) :=
  (D.single v).mean T hn root v

theorem variation (hn : ∑ x, cap x ≤ n) (v : V) :
    (D.tree T).variation v =
      (D.law v).P.variation (fun i ↦ remaining (cell v) (fun x ↦ cap x) ((D.law v).A i)) :=
  (D.single v).variation T hn v

theorem mean_nonneg (v : V) : 0 ≤ (D.tree T).mean v := by
  unfold LiftTree.mean
  split
  · change 0 ≤ ((D.single v).tree T).mass
    rw [PrefixData.mass_eq _ _ v]
    exact sum_nonneg fun x _ ↦ (D.single v).slack_nonneg v x
  exact sum_nonneg fun k _ ↦ (Law.tail_mem ((D.law v).countLaw (cell v)) k.val).1

/-- Total absolute disagreement of a single row. -/
def rowError (v : V) (r : R) :=
  ∑ x, |(D.law v).marginal r x - (D.μ r).mass x|

def errorAt (v : V) := ∑ r, D.rowError v r

/-- Capacity minus the occupation computed under the global marginals.
This quantity may be negative. -/
def globalRoom (s : X → Prop) :=
  ∑ x, ((cap x : ℝ) - ∑ r, (D.μ r).mass x) * mark (s x)

theorem globalRoom_eq (s : X → Prop) :
    D.globalRoom s = (cellCap cap s : ℝ) - ∑ r, (D.μ r).avg (fun x ↦ mark (s x)) := by
  simp only [globalRoom, RowCharge.Law.avg, sub_mul, sum_sub_distrib, sum_mul, cellCap_cast]
  rw [sum_comm (f := fun x r ↦ (D.μ r).mass x * mark (s x))]

theorem rowError_nonneg (v : V) (r : R) : 0 ≤ D.rowError v r :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem errorAt_nonneg (v : V) : 0 ≤ D.errorAt v :=
  sum_nonneg fun r _ ↦ D.rowError_nonneg v r

theorem rowError_le (v : V) (r : R) : D.rowError v r ≤ 2 := by
  calc
    _ ≤ ∑ x, ((D.ν v r).mass x + (D.μ r).mass x) := by
      apply sum_le_sum
      intro x _
      change |(D.ν v r).mass x - _| ≤ _
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ((D.ν v r).nn _),
        abs_of_nonneg ((D.μ r).nn _)])
    _ = 2 := by rw [sum_add_distrib, (D.ν v r).total, (D.μ r).total]; norm_num

theorem event_rowError (v : V) (r : R) (s : X → Prop) :
    |D.localProb v r s - (D.μ r).avg (fun x ↦ mark (s x))| ≤ D.rowError v r := by
  unfold localProb RowCharge.Law.avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  change |_ - _| ≤ |(D.ν v r).mass x - _|
  by_cases h : s x
  · simp [h]
  simp [h,abs_nonneg]

theorem localRoom_error (v : V) (s : X → Prop) :
    |(D.single v).roomFor s - D.globalRoom s| ≤ D.errorAt v := by
  rw [PrefixData.roomFor_eq, globalRoom_eq, sub_sub_sub_cancel_left, abs_sub_comm,
    ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ D.event_rowError v r s)

variable [Fintype V]

/-- The root is excluded from the penalty. -/
def E := ∑ v ∈ T.edges, D.errorAt v

theorem E_nonneg : 0 ≤ D.E T := sum_nonneg fun v _ ↦ D.errorAt_nonneg v

theorem E_le : D.E T ≤ (Fintype.card V : ℝ) * (Fintype.card R * 2 : ℝ) := by
  calc
    _ ≤ ∑ v, D.errorAt v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ ↦ D.errorAt_nonneg v)
    _ ≤ ∑ _ : V, ∑ _ : R, (2 : ℝ) := sum_le_sum fun v _ ↦
      sum_le_sum fun r _ ↦ D.rowError_le v r
    _ = _ := by simp

theorem errorAt_le {v : V} (hv : v ∈ T.edges) : D.errorAt v ≤ D.E T :=
  single_le_sum (fun j _ ↦ D.errorAt_nonneg j) hv

theorem row_le_E {v : V} (hv : v ∈ T.edges) (r : R) : D.rowError v r ≤ D.E T :=
  (single_le_sum (fun j _ ↦ D.rowError_nonneg v j) (mem_univ r)).trans (D.errorAt_le T hv)

theorem event_error {v : V} (hv : v ∈ T.edges) (r : R) (s : X → Prop) :
    |D.localProb v r s - (D.μ r).avg (fun x ↦ mark (s x))| ≤ D.E T :=
  (D.event_rowError v r s).trans (D.row_le_E T hv r)

theorem mean_error (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (v : V) :
    |(D.tree T).mean v - D.globalRoom (cell v)| ≤ D.E T := by
  by_cases hv : v = T.root
  · subst v
    have h (r : R) : (D.μ r).avg (fun x ↦ mark (cell T.root x)) = 1 := by
      simpa [RowCharge.Law.avg, root] using (D.μ r).total
    rw [D.globalRoom_eq]
    simp only [h]
    simpa [LiftTree.mean,tree,cellCap,root] using D.E_nonneg T
  rw [D.mean T hn root]
  exact (D.localRoom_error v _).trans (D.errorAt_le T (mem_erase.mpr ⟨hv,mem_univ _⟩))

theorem terminal_error (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    {v : V} (hv : v ∈ T.edges) (w : V) :
    |(D.single v).roomFor (cell w) - (D.tree T).mean w| ≤ 2 * D.E T := by
  apply (abs_sub_le _ (D.globalRoom (cell w)) _).trans
  rw [abs_sub_comm _ ((D.tree T).mean w), two_mul]
  exact add_le_add ((D.localRoom_error v _).trans (D.errorAt_le T hv))
    (D.mean_error T hn root w)

/-- Only vertices with children are required to partition their cell. -/
def Partitions (cell : V → X → Prop) (T : LiftTree V (Fin n)) : Prop :=
  ∀ w, (T.edges.filter fun v ↦ T.parent v = w).Nonempty →
    ∀ x, ∑ v ∈ T.edges with T.parent v = w, mark (cell v x) = mark (cell w x)

/-- Summing the actual errors over the children costs at most one E. -/
theorem children_error (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (part : Partitions cell T) (w : V)
    (hw : (T.edges.filter fun v ↦ T.parent v = w).Nonempty) :
    |(∑ v ∈ T.edges with T.parent v = w, (D.tree T).mean v) - (D.tree T).mean w| ≤
      2 * D.E T := by
  have eq : ∑ v ∈ T.edges with T.parent v = w, D.globalRoom (cell v) =
      D.globalRoom (cell w) := by
    unfold globalRoom
    rw [sum_comm]
    simp only [← mul_sum, part w hw]
  apply (abs_sub_le _ (D.globalRoom (cell w)) _).trans
  rw [two_mul, abs_sub_comm _ ((D.tree T).mean w)]
  refine add_le_add ?_ (D.mean_error T hn root w)
  rw [← eq, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun v _ _ ↦ D.errorAt_nonneg v) : ∑ v ∈ T.edges with T.parent v = w, D.errorAt v ≤ D.E T)
  apply sum_le_sum
  intro v _
  rw [D.mean T hn root]
  exact D.localRoom_error v _

theorem childBalance (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (part : Partitions cell T) : ChildBalance (D.tree T) (fun _ ↦ 2 * D.E T) := by
  intro w
  by_cases hw : (T.edges.filter fun v ↦ T.parent v = w).Nonempty
  · exact sub_le_iff_le_add'.mp (abs_le.mp (D.children_error T hn root part w hw)).2
  change (∑ v ∈ T.edges with T.parent v = w, (D.tree T).mean v) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hw, sum_empty]
  exact add_nonneg (D.mean_nonneg T w) (mul_nonneg (by norm_num) (D.E_nonneg T))

/-- Geometry supplies the metric and edge bounds. Probability and mass
validity follow from the laws, independently of disagreement. -/
theorem valid (self : ∀ x, T.dist x x = 0)
    (tri : ∀ x y z, T.dist x z ≤ T.dist x y + T.dist y z)
    (symm : ∀ x y, T.dist x y = T.dist y x)
    (pos : ∀ v ∈ T.edges, 0 < T.len v)
    (bound : ∀ v ∈ T.edges, T.dist v (T.parent v) ≤ T.len v) :
    (D.tree T).Valid := by
  refine ⟨self,tri,symm,pos,bound,?_,((D.single T.root).valid T self tri symm pos bound).mass⟩
  exact fun v _ k ↦ Law.tail_mem ((D.law v).countLaw (cell v)) k.val

end SeparateLaws
end OnlineMetricMatching.PathAllocation
