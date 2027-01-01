module

public import OnlineMetricMatching.PathAllocation.Lift.Lift
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.MatrixRepairFlow
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret

/-!
# Route coordinates on a product of simplexes

All offers use the same index type. A forbidden pair has the same effect as
the dummy. Even before the marginal constraints hold, the total visible
flow is bounded by twice the weight. Conversely every feasible plan can be
encoded, including at zero weight. Only real edges contribute to the value.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.FlowCoordinates

variable {V O I N : Type} [Fintype V] [Fintype N]
    {A : LiftState V O I} {T : LiftTree V N} {z : V → O → V → V → ℝ}

abbrev Point (V O : Type) := V → O → Option (V × V) → ℝ

def IsPoint (u : Point V O) : Prop := ∀ v o, Updates.IsProb (u v o)

variable {u : Point V O}

def eligible (A : LiftState V O I) (v : V) (o : O) (t d : V) : Prop :=
  (A.routes v).edge o t ∧ (A.routes v).allowed t d

def decode (A : LiftState V O I) (u : Point V O) (v : V) (o : O) (t d : V) : ℝ :=
  if eligible A v o t d then 2 * (A.routes v).weight o * u v o (some (t,d)) else 0

def violation [Fintype O] (T : LiftTree V N) (A : LiftState V O I) (u : Point V O) : ℝ :=
  ∑ v ∈ T.edges, flowViolation (A.routes v).cap T.mean (collapse (decode A u v))

theorem violation_nonneg [Fintype O] (T : LiftTree V N) (A : LiftState V O I) (u : Point V O) :
    0 ≤ violation T A u :=
  sum_nonneg fun _ _ ↦ add_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)

omit [Fintype V] in
theorem support (A : LiftState V O I) (u : Point V O) (v : V) (o : O) (t d : V)
    (h : ¬ eligible A v o t d) : decode A u v o t d = 0 :=
  ite_eq_right h

theorem nonneg (hu : IsPoint u) {v : V} {o : O} (hw : 0 ≤ 2 * (A.routes v).weight o)
    (t d : V) : 0 ≤ decode A u v o t d := by
  unfold decode
  split
  · exact mul_nonneg hw ((hu v o).1 _)
  · exact le_rfl

theorem total_le (hu : IsPoint u) {v : V} {o : O} (hw : 0 ≤ 2 * (A.routes v).weight o) :
    ∑ t, collapse (decode A u v) o t ≤ 2 * (A.routes v).weight o := by
  have h := (hu v o).2
  rw [Fintype.sum_option, Fintype.sum_prod_type] at h
  calc
    _ ≤ ∑ t, ∑ d, 2 * (A.routes v).weight o * u v o (some (t,d)) := by
      refine sum_le_sum fun t _ ↦ sum_le_sum fun d _ ↦ ?_
      unfold decode
      split
      · exact le_rfl
      · exact mul_nonneg hw ((hu v o).1 _)
    _ ≤ _ := by
      simp only [← mul_sum]
      exact mul_le_of_le_one_right hw ((le_add_of_nonneg_left ((hu v o).1 none)).trans_eq h)

theorem path_mem (hu : IsPoint u) {v : V} {o : O} (hw : 0 ≤ 2 * (A.routes v).weight o)
    (path : Finset (V × V)) :
    routeFlow o path (decode A u v) ∈ Set.Icc 0 (2 * (A.routes v).weight o) := by
  refine ⟨sum_nonneg fun _ _ ↦ nonneg hu hw _ _, ?_⟩
  unfold routeFlow
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ path) (fun _ _ _ ↦ nonneg hu hw _ _)).trans
  rw [Fintype.sum_prod_type]
  exact total_le hu hw

/-- A step may have no eligible slot, even if its path list is nonempty. -/
def active (A : LiftState V O I) (v : V) (o : O) (path : Finset (V × V)) :=
  ∃ j ∈ path, eligible A v o j.1 j.2

omit [Fintype V] in
theorem absent {v : V} {o : O} {path : Finset (V × V)} (h : ¬active A v o path) :
    routeFlow o path (decode A u v) = 0 :=
  sum_eq_zero fun j hj ↦ support A u v o _ _ fun he ↦ h ⟨j,hj,he⟩

omit [Fintype V] in
theorem zero_weight {v : V} {o : O} (hw : (A.routes v).weight o = 0)
    (path : Finset (V × V)) : routeFlow o path (decode A u v) = 0 := by
  simp [routeFlow, decode, hw]

def mix (γ : ℝ) (u : Point V O) : Point V O :=
  fun v o j ↦ (1 - γ) * u v o j + γ / Fintype.card (Option (V × V))

theorem mix_point (hu : IsPoint u) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    IsPoint (mix γ u) := by
  intro v o
  refine ⟨fun j ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hg') ((hu v o).1 j))
    (by positivity), ?_⟩
  have hc : (Fintype.card (Option (V × V)) : ℝ) ≠ 0 := by positivity
  simp only [mix, sum_add_distrib, ← mul_sum, (hu v o).2, sum_const, card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hc, mul_one, sub_add_cancel]

theorem mix_lower (hu : IsPoint u) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {v : V} {o : O} {path : Finset (V × V)} (hw : 0 < (A.routes v).weight o)
    (ha : active A v o path) :
    2 * (A.routes v).weight o * γ / Fintype.card (Option (V × V)) ≤
      routeFlow o path (decode A (mix γ u) v) := by
  obtain ⟨j,hj,he⟩ := ha
  have h : 0 ≤ 2 * (A.routes v).weight o := by positivity
  unfold routeFlow
  apply le_trans _ (single_le_sum (fun _ _ ↦ nonneg (mix_point hu hg hg') h _ _) hj)
  rw [decode, ite_eq_left he, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr hg') ((hu v o).1 _))) h

/-- Put the unused probability at the dummy. Real division by zero
returns zero, hence this also fills padded blocks correctly. -/
def block (w : ℝ) (x : V → V → ℝ) : Option (V × V) → ℝ
  | none => 1 - ∑ t, ∑ d, x t d / w
  | some j => x j.1 j.2 / w

private theorem block_prob {w : ℝ} {x : V → V → ℝ} (hn : ∀ t d, 0 ≤ x t d)
    (hl : ∑ t, ∑ d, x t d ≤ w) : Updates.IsProb (block w x) := by
  have hw := (sum_nonneg fun t _ ↦ sum_nonneg fun d _ ↦ hn t d).trans hl
  constructor
  · rintro (_ | j)
    · simp only [block, ← sum_div, sub_nonneg]
      rcases hw.eq_or_lt with h | h
      · simp [← h]
      · exact (div_le_one h).mpr hl
    · exact div_nonneg (hn _ _) hw
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    exact sub_add_cancel _ _

private theorem entry_le {x : V → V → ℝ} (hn : ∀ t d, 0 ≤ x t d) (t d : V) :
    x t d ≤ ∑ j, ∑ k, x j k :=
  (single_le_sum (fun k _ ↦ hn t k) (mem_univ d)).trans
    (single_le_sum (fun j _ ↦ sum_nonneg fun k _ ↦ hn j k) (mem_univ t))

/-- The root uses a fixed point mass at the dummy. -/
def encode (T : LiftTree V N) (A : LiftState V O I) (z : V → O → V → V → ℝ) :
    Point V O := fun v o ↦
  if v ∈ T.edges then block (2 * (A.routes v).weight o) (z v o)
  else block 0 (fun _ _ ↦ 0)

variable [Fintype O] (hz : LiftPlans T A z)
    (hc : ∀ v ∈ T.edges, ∀ o, (A.routes v).cap o ≤ 2 * (A.routes v).weight o)

include hz hc in
theorem encode_point : IsPoint (encode T A z) := by
  intro v o
  unfold encode
  split
  · rename_i hv
    exact block_prob ((hz v hv).nonneg o) (((hz v hv).feasible.offer o).trans (hc v hv o))
  · exact block_prob (fun _ _ ↦ le_rfl) (by simp)

include hz hc in
theorem decode_encode (v : V) (hv : v ∈ T.edges) : decode A (encode T A z) v = z v := by
  funext o t d
  have hp := hz v hv
  have hn := hp.nonneg o
  rw [decode, encode, ite_eq_left hv]
  split
  · rw [block]
    by_cases hw : 2 * (A.routes v).weight o = 0
    · have he := (entry_le hn t d).trans ((hp.feasible.offer o).trans (hc v hv o))
      rw [hw, zero_mul]
      exact le_antisymm (hn t d) (he.trans_eq hw)
    · exact mul_div_cancel₀ _ hw
  · rename_i h
    by_cases he : (A.routes v).edge o t
    · exact (hp.support o t d fun ha ↦ h ⟨he,ha⟩).symm
    · exact le_antisymm (hn t d) ((single_le_sum (fun k _ ↦ hn t k) (mem_univ d)).trans_eq
        (hp.feasible.support o t he))

include hz hc in
theorem exact_of_plans [Fintype I] :
    ∃ u, IsPoint u ∧ violation T A u = 0 ∧ (∀ v ∈ T.edges, decode A u v = z v) ∧
      ∀ β δ ρ f, liftValue T A β δ ρ f (decode A u) = liftValue T A β δ ρ f z := by
  have he := decode_encode hz hc
  refine ⟨encode T A z, encode_point hz hc, ?_, he, ?_⟩
  · apply sum_eq_zero
    intro v hv
    rw [he v hv]
    have hp := (hz v hv).feasible
    exact add_eq_zero_iff_of_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)
      (sum_nonneg fun _ _ ↦ le_max_right _ _) |>.mpr
        ⟨sum_eq_zero fun o _ ↦ max_eq_right (sub_nonpos.mpr (hp.offer o)),
         sum_eq_zero fun t _ ↦ max_eq_right (sub_nonpos.mpr (hp.terminal t))⟩
  · intro β δ ρ f
    unfold liftValue
    congr 1
    exact sum_congr rfl fun v hv ↦ by rw [he v hv]

end OnlineMetricMatching.PathAllocation.FlowCoordinates
