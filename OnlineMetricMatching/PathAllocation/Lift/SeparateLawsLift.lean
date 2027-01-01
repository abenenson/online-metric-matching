module

public import OnlineMetricMatching.PathAllocation.Laws.SeparateLawsCoverage
public import OnlineMetricMatching.PathAllocation.Laws.SeparateLawsDeletion

/-!
# Price lifting with disagreement

The linear error coefficient is twice the diameter times the vertex count
times the sum of the two cap counts plus two. The coefficient is independent
of the individual probabilities, assignments and prices.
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

variable [Fintype V] {O I : Type} [Fintype O] {A : LiftState V O I}
    {β δ ρ d : ℝ} {J : ℕ} {f g : V → ℝ}

private theorem budget_le (p : LiftBudget β δ ρ J) : 8 * β ≤ 1 := by
  have ratio : 1 ≤ (1 + δ) / (1 - δ) :=
    (le_div_iff₀ (sub_pos.mpr p.lt_one)).mpr (by linarith [p.delta])
  have coeff : 1 ≤ endCoeff δ J := by
    unfold endCoeff liftCoeff
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ratio) (by linarith [p.delta])
  calc
    8 * β ≤ 8 * β * endCoeff δ J :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) p.beta.le) coeff
    _ ≤ 8 * β * endCoeff δ J * (J + 1 : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) p.beta.le)
        (zero_le_one.trans coeff)) (by simp)
    _ ≤ _ := p.budget
    _ ≤ 1 := (mul_le_of_le_one_left (pow_nonneg p.rho.le _) (sub_le_self _ p.rho.le)).trans
      (pow_le_one₀ p.rho.le p.unit)

/-- Coefficient of total disagreement in the lift estimate. -/
def liftFactor (V O : Type) [Fintype V] [Fintype O] (d : ℝ) :=
  2 * d * Fintype.card V * (2 + Fintype.card O + Fintype.card V : ℝ)

theorem allowance_nonneg (O : Type) [Fintype O] : 0 ≤ D.allowance T O :=
  mul_nonneg (by positivity) (D.E_nonneg T)

omit [Fintype V] in
/-- Both price functions agree at a live vertex. -/
theorem move_le (diam : ∀ x y, T.dist x y ≤ d)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g)
    {w : V} (hw : g w = f w) (v : V) : (g - f) v ≤ 2 * d := by
  rw [Pi.sub_apply]
  linarith only [hw,hf w v,hg v w,diam w v,diam v w]

theorem error_bound (A : LiftState V O I) (p : LiftBudget β δ ρ J)
    (diam : ∀ x y, T.dist x y ≤ d)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g)
    (hs : ∀ w ∈ A.S, g w = f w) (hn : A.S.Nonempty) :
    liftError (D.tree T) A β δ ρ f g (fun _ ↦ 2 * D.E T) (fun _ ↦ D.allowance T O) ≤
      liftFactor V O d * D.E T := by
  obtain ⟨w,hw⟩ := hn
  have move := move_le T diam hf hg (hs w hw)
  have dn : 0 ≤ d := by linarith only [hf w w,diam w w]
  have da (v : V) : 0 ≤ (g - f) v := sub_nonneg.mpr (le v)
  have hn₁ := D.E_nonneg T
  have hn₂ := D.allowance_nonneg T O
  have disc (v : V) : ρ ^ A.count v ≤ 1 := pow_le_one₀ p.rho.le p.unit
  have first (v : V) :
      ρ ^ A.count v * (2 * D.E T) * (g - f) v ≤ 2 * D.E T * (2*d) :=
    mul_le_mul (mul_le_of_le_one_left (by positivity) (disc v)) (move v) (da v)
      (by positivity)
  have second (v : V) :
      8 * β * ρ ^ A.count v * ((1 - δ) * (g - f) (T.parent v) * D.allowance T O) ≤
        2*d * D.allowance T O := by
    have h₁ := (mul_le_of_le_one_left (pow_nonneg p.rho.le _) (budget_le p)).trans (disc v)
    have h₂ := mul_le_of_le_one_left (da (T.parent v)) (sub_le_self 1 p.delta.le)
    exact (mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr p.lt_one.le) (da _)) hn₂) h₁).trans
      (mul_le_mul_of_nonneg_right (h₂.trans (move _)) hn₂)
  unfold liftError
  apply (add_le_add (sum_le_sum fun v _ ↦ first v)
    (sum_le_sum fun v _ ↦ second v)).trans
  apply (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ ↦ show 0 ≤ 2*d * D.allowance T O by positivity))).trans
  simp only [sum_const, card_univ, nsmul_eq_mul, liftFactor, allowance]
  exact le_of_eq (by ring)

/-- A crude polynomial conversion for combining the lift with a square-root
entropy error. -/
theorem E_sqrt :
    D.E T ≤ (1 + (Fintype.card V : ℝ) * (Fintype.card R * 2 : ℝ)) * Real.sqrt (D.E T) := by
  have hs := Real.sq_sqrt (D.E_nonneg T)
  have hb : Real.sqrt (D.E T) ≤ 1 + (Fintype.card V : ℝ) * (Fintype.card R * 2 : ℝ) := by
    nlinarith only [hs, D.E_le T, sq_nonneg (Real.sqrt (D.E T) - 1), D.E_nonneg T]
  exact hs.symm.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

variable [Fintype I]

/-- The actual means are nonnegative even when the signed global rooms
are negative. Thus the old feasible plan guarantees fresh attainment. -/
theorem reoptimize (A : LiftState V O I) {z : V → O → V → V → ℝ}
    (hz : LiftPlans (D.tree T) A z) (δ : ℝ) (g : V → ℝ) :
    ∃ y, LiftBest (D.tree T) A δ g y := by
  have H (v : V) : ∃ u, v ∈ T.edges → (A.routes v).Best δ (D.tree T).mean g u := by
    by_cases hv : v ∈ T.edges
    · have hc (o : O) := (sum_nonneg fun t _ ↦ (hz v hv).feasible.nonneg o t).trans
        ((hz v hv).feasible.offer o)
      obtain ⟨u,hu⟩ := (A.routes v).exists_best _ hc (D.mean_nonneg T) δ g
      exact ⟨u,fun _ ↦ hu⟩
    exact ⟨0,fun h ↦ (hv h).elim⟩
  choose y hy using H
  exact ⟨y,hy⟩

variable {D T} {z y : V → O → V → V → ℝ}

/-- Lift between any two comparable price vectors agreeing on live vertices. -/
theorem Perturbed.lift (cover : D.Perturbed T A) (trim : Trim O V)
    (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (part : Partitions cell T)
    (data : LiftData (D.tree T) A J) (p : LiftBudget β δ ρ J)
    (diam : ∀ x y, T.dist x y ≤ d) (live : A.S.Nonempty)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g)
    (hs : ∀ w ∈ A.S, g w = f w)
    (hz : LiftBest (D.tree T) A δ f z) (hy : LiftBest (D.tree T) A δ g y) :
    liftValue (D.tree T) A β δ ρ f z ≤
      liftValue (D.tree T) A β δ ρ g y + liftFactor V O d * D.E T := by
  have h := lift_with_error data p hf hg le hs hz.plans hy (D.childBalance T hn root part)
    (fun _ ↦ mul_nonneg (by norm_num) (D.E_nonneg T))
    (fun _ ↦ D.allowance_nonneg T O) (cover.half trim data p hf hz)
  exact h.trans (add_le_add le_rfl (D.error_bound T A p diam hf hg le hs live))

/-- Lift to the largest extension and take new per-cell maximizing allocations. -/
theorem Perturbed.largest (cover : D.Perturbed T A) (trim : Trim O V)
    (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (part : Partitions cell T)
    (data : LiftData (D.tree T) A J) (p : LiftBudget β δ ρ J)
    (diam : ∀ x y, T.dist x y ≤ d) (live : A.S.Nonempty)
    (hf : PriceLip T.dist f) (hz : LiftBest (D.tree T) A δ f z) :
    let g := largestExtension T.dist f A.S live
    PriceLip T.dist g ∧ f ≤ g ∧ (∀ w ∈ A.S, g w = f w) ∧
    ∃ y, LiftBest (D.tree T) A δ g y ∧
      liftValue (D.tree T) A β δ ρ f z ≤
        liftValue (D.tree T) A β δ ρ g y + liftFactor V O d * D.E T := by
  intro g
  obtain ⟨hg,le,hs,_⟩ := largestExtension_spec data.tree.self data.tree.tri hf live
  obtain ⟨y,hy⟩ := D.reoptimize T A hz.plans δ g
  exact ⟨hg,le,hs,y,hy,cover.lift trim hn root part data p diam live hf hg le hs hz hy⟩

end SeparateLaws
end OnlineMetricMatching.PathAllocation
