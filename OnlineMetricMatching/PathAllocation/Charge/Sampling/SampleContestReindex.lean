module

public import OnlineMetricMatching.PathAllocation.Routes.RouteCode
public import OnlineMetricMatching.PathAllocation.Charge.RowChargeCell

/-!
# Comparing a plan with the optimum after deleting one row

The surviving offers retain their paths and prices. The sum over the
larger table is split by reindexing, without changing its allocation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleContest
open Finset
open scoped Classical

/-- The fresh row supplies one copy of the local menu. -/
def insertRow {R L : Type} (r : R) : ({j // j ≠ r} × L) ⊕ L ≃ R × L where
  toFun := Sum.elim (fun o ↦ (o.1.val, o.2)) (fun i ↦ (r,i))
  invFun p := if h : p.1 = r then .inr p.2 else .inl (⟨p.1,h⟩,p.2)
  left_inv := by
    rintro (⟨⟨j,hj⟩,i⟩|i)
    · simp [hj]
    · simp
  right_inv := by
    rintro ⟨j,i⟩
    by_cases h : j = r <;> simp [h]

variable {U O L V I : Type} [Fintype U] [Fintype O] [Fintype L] [Fintype V] [Fintype I]
  {δ C r : ℝ} {a : RowCharge.Offers L}

omit [Fintype I] in
private theorem reindex (B : LiftRoutes V U I) (e : O ⊕ L ≃ U)
    {q : V → ℝ} {y : U → V → V → ℝ} (hy : y ∈ B.Plans q) :
    Routed (fun i ↦ B.edge (e i)) (fun i ↦ B.cap (e i)) q
      (fun _ ↦ B.allowed) (fun i ↦ y (e i)) := by
  change Routed _ _ _ _ _ at hy
  refine ⟨fun i ↦ hy.nonneg (e i), fun i ↦ hy.support (e i),
    fun i ↦ hy.feasible.nonneg (e i), fun i ↦ hy.feasible.support (e i),
    fun i ↦ hy.feasible.offer (e i), fun t ↦ ?_⟩
  exact (e.sum_comp (fun u ↦ collapse y u t)).le.trans (hy.feasible.terminal t)

/-- The algebra of deletion. Only the old plan has to maximize reward. -/
theorem assemble (A : LiftRoutes V O I) (B : LiftRoutes V U I) (e : O ⊕ L ≃ U)
    {g q q' : V → ℝ} {y : U → V → V → ℝ} {x : O → V → V → ℝ}
    (hy : y ∈ B.Plans q) (hx : A.Best δ q' g x) (more : q ≤ q')
    (allowed : A.allowed = B.allowed) (paid : A.paid δ g = B.paid δ g)
    (old : ∀ o, A.edge o = B.edge (e (.inl o)) ∧ A.cap o = B.cap (e (.inl o)) ∧
      A.weight o = B.weight (e (.inl o)))
    (fresh : ∀ i, B.weight (e (.inr i)) = a.weight i ∧
      B.cap (e (.inr i)) = 2 * a.weight i * a.prob i)
    (code : ∀ i, 0 < a.weight i → ∃ b, RowCharge.Code (B.paid δ g)
      (y (e (.inr i))) b C r (a.budget i)) :
    ∃ z : RowCharge.Contest O L V V I δ C r a,
      z.oldValue = A.reward δ g x ∧ z.newValue = B.reward δ g y := by
  have eq (w : O → V → V → ℝ) :
      Routed (fun o ↦ B.edge (e (.inl o))) (fun o ↦ B.cap (e (.inl o))) q'
        (fun _ ↦ B.allowed) w ↔ w ∈ A.Plans q' := by
    rw [← funext (fun o ↦ (old o).1), ← funext (fun o ↦ (old o).2.1), ← allowed]
    rfl
  have pay (w : O → V → V → ℝ) :
      ∑ o, RowCharge.pay (B.paid δ g) δ (A.weight o) (w o) = A.reward δ g w := by
    rw [← paid, A.sum_pay]
  let z : RowCharge.Contest O L V V I δ C r a :=
    { edge := fun i ↦ B.edge (e i)
      allowed := fun _ ↦ B.allowed
      routes := fun _ ↦ B.paid δ g
      oldWeight := A.weight
      supply := fun i ↦ B.cap (e i)
      cap := fun i ↦ (fresh i).2.le
      room := q'
      left := q
      more := more
      before := x
      after := fun i ↦ y (e i)
      feasible := reindex B e hy
      oldFeasible := (eq x).mpr hx.1
      optimum := fun w hw ↦ (pay w).le.trans
        ((hx.2 ((eq w).mp hw)).trans_eq (pay x).symm)
      code := code }
  refine ⟨z, pay x, ?_⟩
  rw [← B.sum_pay, ← e.sum_comp (fun i ↦ RowCharge.pay (B.paid δ g) δ (B.weight i) (y i))]
  refine sum_congr rfl ?_
  rintro (o|i) _
  · exact congrArg (fun w ↦ RowCharge.pay (B.paid δ g) δ w (y (e (.inl o)))) (old o).2.2
  · exact congrArg (fun w ↦ RowCharge.pay (B.paid δ g) δ w (y (e (.inr i)))) (fresh i).1.symm

private theorem empty_plan :
    Routed (fun (_ : O) (_ : V) ↦ False) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ (_ : V) ↦ False) (fun _ _ _ ↦ 0) := by
  constructor
  · exact fun _ _ _ ↦ le_rfl
  · exact fun _ _ _ _ ↦ rfl
  · constructor <;> simp [collapse]

/-- Padding preserves the bare menu. The contest has no admissible
endpoints, so even a positive menu weight incurs no reward. -/
theorem padding (hc : 0 ≤ C) (hr : 0 ≤ r)
    (cap : ∀ i, 0 ≤ 2 * a.weight i * a.prob i) :
    ∃ z : RowCharge.Contest O L V V I δ C r a, z.oldValue = 0 ∧ z.newValue = 0 := by
  let p : RowCharge.Edges V V I := ⟨fun _ ↦ ∅, fun _ ↦ 0, fun _ ↦ 0⟩
  have zero (w : ℝ) (y : V → V → ℝ) : RowCharge.pay p δ w y = 0 := by
    simp [RowCharge.pay, p]
  let z : RowCharge.Contest O L V V I δ C r a :=
    { edge := fun _ _ ↦ False
      allowed := fun _ _ _ ↦ False
      routes := fun _ ↦ p
      oldWeight := fun _ ↦ 0
      supply := fun _ ↦ 0
      cap := cap
      room := fun _ ↦ 0
      left := fun _ ↦ 0
      more := fun _ ↦ le_rfl
      before := fun _ _ _ ↦ 0
      after := fun _ _ _ ↦ 0
      feasible := empty_plan
      oldFeasible := empty_plan
      optimum := by intros; simp [zero]
      code := by
        intro i _
        refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ ?_, fun _ ↦ zero_lt_one, ?_,
          fun _ h ↦ (lt_irrefl _ h).elim, fun _ h ↦ (lt_irrefl _ h).elim⟩
        · change (0 : ℝ) ∈ priceRange
          norm_num [priceRange]
        · simpa [p] using mul_nonneg hc hr }
  exact ⟨z, by simp [RowCharge.Contest.oldValue, z, zero],
    by simp [RowCharge.Contest.newValue, z, zero]⟩

end OnlineMetricMatching.PathAllocation.SampleContest
