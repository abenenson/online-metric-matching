module

public import OnlineMetricMatching.PathAllocation.Lift.LiftRoutes

/-!
# Attainment for routed rewards

`LiftRoutes.exists_best` gives a fresh optimizer at any new prices.
-/

@[expose] public section
noncomputable section

open Set Finset

namespace OnlineMetricMatching.PathAllocation.LiftRoutes

variable {V O I : Type*} [Fintype V] [Fintype O] [Fintype I]
  (R : LiftRoutes V O I) (q : V → ℝ)

omit [Fintype I] in
theorem compact_plans : IsCompact (R.Plans q) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : O → V → V → ℝ)) (b := fun o _ _ ↦ R.cap o))
  · apply isClosed_of_closure_subset
    intro z hz
    have pass {s : Set (O → V → V → ℝ)} (hc : IsClosed s) (h : ∀ u ∈ R.Plans q, u ∈ s) :
        z ∈ s := closure_minimal (fun _ ↦ h _) hc hz
    refine ⟨fun o t d ↦ ?_, fun o t d hd ↦ ?_,
      ⟨fun o t ↦ ?_, fun o t he ↦ ?_, fun o ↦ ?_, fun t ↦ ?_⟩⟩
    · exact pass (s := {u | 0 ≤ u o t d}) (isClosed_le continuous_const (by fun_prop))
        fun _ hu ↦ hu.nonneg o t d
    · exact pass (s := {u | u o t d = 0}) (isClosed_eq (by fun_prop) continuous_const)
        fun _ hu ↦ hu.support o t d hd
    · exact pass (s := {u | 0 ≤ collapse u o t})
        (isClosed_le continuous_const (by unfold collapse; fun_prop))
        fun _ hu ↦ hu.feasible.nonneg o t
    · exact pass (s := {u | collapse u o t = 0})
        (isClosed_eq (by unfold collapse; fun_prop) continuous_const)
        fun _ hu ↦ hu.feasible.support o t he
    · exact pass (s := {u | ∑ t, collapse u o t ≤ R.cap o})
        (isClosed_le (by unfold collapse; fun_prop) continuous_const)
        fun _ hu ↦ hu.feasible.offer o
    · exact pass (s := {u | ∑ o, collapse u o t ≤ q t})
        (isClosed_le (by unfold collapse; fun_prop) continuous_const)
        fun _ hu ↦ hu.feasible.terminal t
  · intro z hz
    refine ⟨hz.nonneg, fun o t d ↦ ?_⟩
    have h : z o t d ≤ collapse z o t :=
      single_le_sum (fun j _ ↦ hz.nonneg o t j) (mem_univ d)
    exact h.trans ((single_le_sum (fun j _ ↦ hz.feasible.nonneg o j)
      (mem_univ t)).trans (hz.feasible.offer o))

/-- Existence is independent of the price lift. In particular a maximizing
plan need not persist when the prices change. -/
theorem exists_best (hc : ∀ o, 0 ≤ R.cap o) (hq : ∀ t, 0 ≤ q t)
    (δ : ℝ) (f : V → ℝ) : ∃ z, R.Best δ q f z := by
  have hn : (R.Plans q).Nonempty := by
    refine ⟨0, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, ?_⟩
    constructor <;> simp [collapse, hc, hq]
  have h : Continuous (R.reward δ f) := by
    unfold reward routeReward
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_offerReward _ _).comp ?_)
    unfold routeFlow
    fun_prop
  exact (R.compact_plans q).exists_isMaxOn hn h.continuousOn

end OnlineMetricMatching.PathAllocation.LiftRoutes
