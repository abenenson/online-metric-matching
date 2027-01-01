module

public import OnlineMetricMatching.PathAllocation.Laws.PrefixData

/-!
# Support and endpoints of the prefix value

The geometry enters the initial value only through the path telescoping
identity and the absence of a discount on occupied cells. At completion,
every feasible routed plan vanishes, independently of the live support.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

namespace PrefixData

variable {cap : X → ℕ} {cell : V → X → Prop} (D : PrefixData cap cell R)
  (T : LiftTree V (Fin n))

omit [Fintype X] in
/-- Every positive sample uses only positive row marginals. -/
theorem support (v : V) (i : (D.law v).I) (hi : 0 < (D.law v).P.p i) (r : R) :
    0 < D.μ r ((D.law v).A i r) := by
  rw [← D.common v]
  let L := D.law v
  apply lt_of_lt_of_le _ (single_le_sum
    (fun j _ ↦ mul_nonneg (L.P.nn j) (mark_nn (L.A j r = L.A i r))) (mem_univ i))
  simpa using hi

theorem no_room (v : V) (h : ∀ x, cell v x → D.slack x = 0) : D.roomFor (cell v) = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : cell v x
  · rw [h x hx, zero_mul]
  rw [mark_false hx, mul_zero]

theorem deterministic (v : V) (m : ℕ)
    (hc : ∀ i, 0 < (D.law v).P.p i → ((D.law v).count (cell v) i).val = m)
    (k : ℕ) : D.tails v k = mark (k < m) := by
  unfold tails Law.tail LocalLaw.countLaw
  rw [Law.avg_image]
  apply Eq.trans _ ((D.law v).P.const (mark (k < m)))
  apply sum_congr rfl
  intro i _
  rcases ((D.law v).P.nn i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  simp only [hc i h]

theorem initial_tail [IsEmpty R] (v : V) (k : ℕ) :
    D.tails v k = mark (k < cellCap cap (cell v)) := by
  apply D.deterministic
  intro i _
  simp [LocalLaw.count]

theorem final_slack (v : V) (full : Fintype.card R = ∑ x, cap x) (x : X) :
    D.slack x = 0 := by
  have h : ∑ y, D.slack y = 0 := by
    unfold slack
    rw [sum_sub_distrib, sum_comm (f := fun x r ↦ D.μ r x)]
    have ht (r : R) : ∑ y, D.μ r y = 1 := (D.rowLaw v r).total
    simp [ht, full]
  exact (sum_eq_zero_iff_of_nonneg (fun y _ ↦ D.slack_nonneg v y)).mp h x (mem_univ x)

theorem final_tail (hn : ∑ x, cap x ≤ n) (full : Fintype.card R = ∑ x, cap x)
    (v : V) (k : Fin n) : (D.tree T).tail v k = 0 := by
  have he := (D.sum_tail T hn v).trans
    (D.no_room v (fun x _ ↦ D.final_slack v full x))
  exact (sum_eq_zero_iff_of_nonneg (fun i _ ↦
    (Law.tail_mem ((D.law v).countLaw (cell v)) i.val).1)).mp he k (mem_univ k)

variable [Fintype V] {O I : Type} [Fintype O] [Fintype I]
  {A : LiftState V O I} {z : V → O → V → V → ℝ}

/-- If either all offers or all terminals have zero capacity, every
nonnegative extension amount is zero. -/
private theorem reward_zero {q f : V → ℝ} {s : LiftRoutes V O I} {u : O → V → V → ℝ}
    (hu : u ∈ s.Plans q) (h : (∀ o, s.cap o = 0) ∨ (∀ t, q t = 0)) (δ : ℝ) :
    s.reward δ f u = 0 := by
  have he (o : O) (t d : V) : u o t d = 0 := by
    have hl : u o t d ≤ collapse u o t :=
      single_le_sum (fun j _ ↦ hu.nonneg o t j) (mem_univ d)
    apply le_antisymm _ (hu.nonneg o t d)
    apply hl.trans
    rcases h with h | h
    · exact (single_le_sum (fun j _ ↦ hu.feasible.nonneg o j) (mem_univ t)).trans
        ((hu.feasible.offer o).trans_eq (h o))
    exact (single_le_sum (fun j _ ↦ hu.feasible.nonneg j t) (mem_univ o)).trans
      ((hu.feasible.terminal t).trans_eq (h t))
  simp [LiftRoutes.reward, routeReward, routeFlow, he, offerReward, flowEntropy]

theorem final_value (hn : ∑ x, cap x ≤ n) (full : Fintype.card R = ∑ x, cap x)
    (feas : ∀ v ∈ T.edges, z v ∈ (A.routes v).Plans (D.tree T).mean)
    (β δ ρ : ℝ) (f : V → ℝ) : liftValue (D.tree T) A β δ ρ f z = 0 := by
  have hm : (D.tree T).mass = 0 := by simp [tree,full]
  have hq (v : V) : (D.tree T).mean v = 0 := by
    simp [LiftTree.mean, hm, D.final_tail T hn full]
  rw [liftValue, hm, zero_mul, zero_add]
  apply sum_eq_zero
  intro v hv
  rw [reward_zero (f := f) (feas v hv) (.inr hq)]
  simp [LiftTree.term, hq, D.final_tail T hn full, tailValue]

theorem initial_value [IsEmpty R] (hn : ∑ x, cap x ≤ n)
    (pos : ∀ v ∈ T.edges, 0 < T.len v)
    (live : ∀ v ∈ T.edges, 0 < cellCap cap (cell v) → A.count v = 0)
    (empty : ∀ v ∈ T.edges, ∀ o, (A.routes v).cap o = 0)
    (feas : ∀ v ∈ T.edges, z v ∈ (A.routes v).Plans (D.tree T).mean)
    (β δ ρ : ℝ) (f : V → ℝ) (leaf : X → V)
    (path : ∀ x, f T.root +
      ∑ v ∈ T.edges, (f v - f (T.parent v)) * mark (cell v x) = f (leaf x)) :
    liftValue (D.tree T) A β δ ρ f z = ∑ x, (cap x : ℝ) * f (leaf x) := by
  have term (v) (hv : v ∈ T.edges) :
      (D.tree T).term β (ρ ^ A.count v) f v =
        (f v - f (T.parent v)) * (cellCap cap (cell v) : ℝ) := by
    have ht (k : Fin n) :
        tailValue β ((D.tree T).tail v k, (D.tree T).slope f v) =
          (D.tree T).slope f v * (D.tree T).tail v k := by
      change tailValue β (D.tails v k.val, _) = _ * D.tails v k.val
      rw [D.initial_tail]
      by_cases h : k.val < cellCap cap (cell v) <;> simp [h,tailValue]
    rw [LiftTree.term, LiftTree.mean_edge (T := D.tree T) hv]
    simp only [ht, ← mul_sum, D.sum_tail T hn, roomFor_eq, Fintype.sum_empty, sub_zero]
    rcases (Nat.zero_le (cellCap cap (cell v))).eq_or_lt with h | h
    · simp [← h]
    rw [live v hv h, pow_zero, one_mul, sub_self, zero_mul, zero_mul, sub_zero]
    change T.len v * ((f v - f (T.parent v)) / T.len v * _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ (pos v hv).ne']
  rw [liftValue]
  have start : (D.tree T).mass = ∑ x, (cap x : ℝ) := by simp [tree]
  rw [start, sum_mul]
  simp_rw [← path, mul_add, mul_sum]
  conv_rhs => rw [sum_add_distrib, sum_comm (s := univ) (t := T.edges)]
  apply congrArg (fun a ↦ (∑ x, (cap x : ℝ) * f T.root) + a)
  apply sum_congr rfl
  intro v hv
  rw [term v hv, reward_zero (f := f) (feas v hv) (.inl (empty v hv)), mul_zero,
    add_zero, cellCap_cast, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

end PrefixData
end OnlineMetricMatching.PathAllocation
