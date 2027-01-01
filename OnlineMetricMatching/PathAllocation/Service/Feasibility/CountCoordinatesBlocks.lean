module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.CountCoordinatesSupport

/-!
# Reading the count and row blocks

These statistics use the simplex coordinates directly. Each vertex has the
same kind of blocks, but only nonroot vertices contribute to discrepancy and
violations. The root mean is the deterministic remaining total.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X V R : Type} [Fintype X] [Fintype R] {n : ℕ}

/-- Independent common rows, count laws and joint count-site rows. -/
structure CountCoordinates (cap : X → ℕ) (cell : V → X → Prop) (R : Type) [Fintype R] where
  μ : R → RowCharge.Law X
  count : ∀ v, Law (CountIndex cap (cell v) (Fintype.card R))
  branch : ∀ v, R → Law (CountIndex cap (cell v) (Fintype.card R) × X)

namespace CountCoordinates
variable {cap : X → ℕ} {cell : V → X → Prop}

/-- Construct from the probability blocks of an update point. -/
def ofProb (μ : R → X → ℝ)
    (p : ∀ v, CountIndex cap (cell v) (Fintype.card R) → ℝ)
    (a : ∀ v, R → CountIndex cap (cell v) (Fintype.card R) × X → ℝ)
    (hm : ∀ r, Updates.IsProb (μ r)) (hp : ∀ v, Updates.IsProb (p v))
    (ha : ∀ v r, Updates.IsProb (a v r)) : CountCoordinates cap cell R where
  μ r := ⟨μ r,(hm r).1,(hm r).2⟩
  count v := ⟨p v,(hp v).1,(hp v).2⟩
  branch v r := ⟨a v r,(ha v r).1,(ha v r).2⟩

variable (C : CountCoordinates cap cell R) (T : LiftTree V (Fin n))

/-- The corresponding raw coordinates can be inserted into any product point. -/
theorem blocks :
    (∀ r, Updates.IsProb (C.μ r).mass) ∧ (∀ v, Updates.IsProb (C.count v).p) ∧
      ∀ v r, Updates.IsProb (C.branch v r).p :=
  ⟨fun r ↦ ⟨(C.μ r).nn,(C.μ r).total⟩, fun v ↦ ⟨(C.count v).nn,(C.count v).total⟩,
    fun v r ↦ ⟨(C.branch v r).nn,(C.branch v r).total⟩⟩

/-- Joint rows sliced by count, without dividing by the branch weight. -/
def matrix (v : V) (b : CountIndex cap (cell v) (Fintype.card R)) (r : R) (x : X) :=
  (C.branch v r).p (b,x)

/-- Site probability obtained by dropping the count coordinate. -/
def marginal (v : V) (r : R) (x : X) := ∑ b, C.matrix v b r x

/-- The threshold may be larger than the cell capacity. -/
def tails (v : V) (k : ℕ) := countTail (C.count v) k

/-- Substitute the explicit tail sums, keeping the geometry. -/
def tree : LiftTree V (Fin n) :=
  { T with tail := fun v k ↦ C.tails v k.val,
           mass := (↑(∑ x, cap x) : ℝ) - Fintype.card R }

private theorem prob_mem {A : Type} [Fintype A] {a : A → ℝ} (ha : Updates.IsProb a) (i : A) :
    a i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ha.1 i, (single_le_sum (fun j _ ↦ ha.1 j) (mem_univ i)).trans_eq ha.2⟩

theorem common_mem (r : R) (x : X) : (C.μ r).mass x ∈ Set.Icc (0 : ℝ) 1 :=
  prob_mem (C.blocks.1 r) x

theorem count_mem (v : V) (b) : (C.count v).p b ∈ Set.Icc (0 : ℝ) 1 :=
  prob_mem (C.blocks.2.1 v) b

theorem matrix_mem (v : V) (b) (r : R) (x : X) : C.matrix v b r x ∈ Set.Icc (0 : ℝ) 1 :=
  prob_mem (C.blocks.2.2 v r) (b,x)

theorem marginal_prob (v : V) (r : R) : Updates.IsProb (C.marginal v r) := by
  refine ⟨fun x ↦ sum_nonneg fun b _ ↦ (C.matrix_mem v b r x).1, ?_⟩
  unfold marginal matrix
  rw [sum_comm]
  simpa only [Fintype.sum_prod_type] using (C.branch v r).total

theorem marginal_mem (v : V) (r : R) (x : X) : C.marginal v r x ∈ Set.Icc (0 : ℝ) 1 :=
  prob_mem (C.marginal_prob v r) x

theorem tails_mem (v : V) (k : ℕ) : C.tails v k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tails,countTail_eq]
  exact Law.tail_mem _ _

theorem padded (v : V) (k : Fin n) (hk : cellCap cap (cell v) ≤ k.val) :
    (C.tree T).tail v k = 0 := by
  change countTail (C.count v) k.val = 0
  rw [countTail_eq]
  exact Law.tail_zero _ hk

/-- The sum of padded tails is the count block expectation. -/
theorem sum_tail (hn : ∑ x, cap x ≤ n) (v : V) :
    ∑ k, (C.tree T).tail v k = ∑ b, (C.count v).p b * (b.val.val : ℝ) := by
  change ∑ k : Fin n, countTail (C.count v) k.val = _
  simp only [countTail_eq]
  let P := extendCounts (C.count v)
  refine (P.sum_padded ((cellCap_le cap (cell v)).trans hn) id rfl).trans ?_
  change ∑ k ∈ range _, P.tail k = _
  rw [← P.mean_tail]
  unfold Law.avg
  rw [sum_possible (t := Fintype.card R) _ (fun b h ↦ by simp [P,extendCounts,h])]
  exact sum_congr rfl fun b _ ↦ by simp [P,extendCounts,b.property]

theorem mass_mem (h : Fintype.card R ≤ ∑ x, cap x) :
    (C.tree T).mass ∈ Set.Icc (0 : ℝ) (∑ x, cap x : ℕ) :=
  ⟨sub_nonneg.mpr (by exact_mod_cast h), sub_le_self _ (Nat.cast_nonneg _)⟩

/-- Original violations, summed over the possible counts at this cell. -/
def violationAt (v : V) :=
  ∑ b, branchViolation cap (cell v) b.val ((C.count v).p b) (C.matrix v b)

theorem violationAt_nonneg (v : V) : 0 ≤ C.violationAt v := by
  apply sum_nonneg
  intro b _
  unfold branchViolation matrixViolation rowError excess
  exact add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)

variable [Fintype V]

/-- Count all common row, count and joint row entries, including root blocks. -/
theorem entries_le (cap : X → ℕ) (cell : V → X → Prop) (R : Type) [Fintype R] :
    Fintype.card R * Fintype.card X +
      ∑ v, (Fintype.card (CountIndex cap (cell v) (Fintype.card R)) +
        Fintype.card R * Fintype.card (CountIndex cap (cell v) (Fintype.card R) × X)) ≤
    Fintype.card R * Fintype.card X +
      Fintype.card V * (((∑ x, cap x) + 1) +
        Fintype.card R * (((∑ x, cap x) + 1) * Fintype.card X)) := by
  apply Nat.add_le_add_left
  rw [← show #(univ : Finset V) = Fintype.card V from card_univ, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v _
  exact Nat.add_le_add ((CountIndex.card_le _ _ _).trans
    (Nat.add_le_add_right (cellCap_le _ _) 1))
    (Nat.mul_le_mul_left _ (CountIndex.pair_card_le _ _ _))

omit [Fintype V] in
/-- Bounds on all means before the repair. -/
theorem mean_mem (h : Fintype.card R ≤ ∑ x, cap x) (hn : ∑ x, cap x ≤ n) (v : V) :
    (C.tree T).mean v ∈ Set.Icc (0 : ℝ) (∑ x, cap x : ℕ) := by
  unfold LiftTree.mean
  split
  · exact C.mass_mem T h
  refine ⟨sum_nonneg fun k _ ↦ (C.tails_mem v k.val).1,?_⟩
  rw [C.sum_tail T hn v]
  calc
    _ ≤ ∑ b, (C.count v).p b * (↑(∑ x, cap x) : ℝ) := by
      apply sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        ((Nat.le_of_lt_succ b.val.isLt).trans (cellCap_le cap (cell v)))) ((C.count v).nn b)
    _ = _ := by rw [← sum_mul,(C.count v).total,one_mul]

/-- Discrepancy from the common rows before enforcing feasibility. -/
def E := ∑ v ∈ T.edges, tableDistance (C.marginal v) (fun r ↦ (C.μ r).mass)

/-- The root contributes no matrix penalty. -/
def violation := ∑ v ∈ T.edges, C.violationAt v

theorem violation_nonneg : 0 ≤ C.violation T :=
  sum_nonneg fun v _ ↦ C.violationAt_nonneg v

theorem E_nonneg : 0 ≤ C.E T :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

theorem E_le : C.E T ≤ (Fintype.card V : ℝ) * (Fintype.card R * 2 : ℝ) := by
  have hr (v : V) (r : R) : ∑ x, |C.marginal v r x - (C.μ r).mass x| ≤ 2 := by
    calc
      _ ≤ ∑ x, (C.marginal v r x + (C.μ r).mass x) := sum_le_sum fun x _ ↦
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ((C.marginal_prob v r).1 x),
          abs_of_nonneg ((C.μ r).nn x)])
      _ = 2 := by rw [sum_add_distrib,(C.marginal_prob v r).2,(C.μ r).total]; norm_num
  calc
    _ ≤ ∑ _ ∈ T.edges, ∑ _ : R, (2 : ℝ) := sum_le_sum fun v _ ↦ sum_le_sum fun r _ ↦ hr v r
    _ ≤ ∑ _ : V, ∑ _ : R, (2 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by simp

/-- Repair all local tables, with the same common vectors and count sums.
The full equality of trees preserves every mean, including the root. -/
theorem repair :
    ∃ D : SeparateLaws cap cell R, D.μ = C.μ ∧ D.tails = C.tails ∧
      D.tree T = C.tree T ∧ |C.E T - D.E T| ≤ 3 * C.violation T := by
  obtain ⟨L,hp,_,_,_,hd⟩ := repairDiscrepancy T.edges cell (fun r ↦ (C.μ r).mass)
    C.count C.matrix (fun v b r x ↦ (C.branch v r).nn (b,x))
  let D : SeparateLaws cap cell R := ⟨L,C.μ⟩
  have ht : D.tails = C.tails := by
    funext v k
    change ((L v).countLaw (cell v)).tail k = countTail (C.count v) k
    rw [hp,countTail_eq]
  refine ⟨D,rfl,ht,?_,hd⟩
  rw [SeparateLaws.tree,tree,ht]

end CountCoordinates
end OnlineMetricMatching.PathAllocation
