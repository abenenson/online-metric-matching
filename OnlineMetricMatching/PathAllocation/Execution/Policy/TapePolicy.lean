module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicyLaw
public import OnlineMetricMatching.PathAllocation.Execution.Policy.NormalizedPolicy

/-!
# From the numbered component command to both matching bounds

`Implementation` asks for realization of the specified service and, above
the command's cutoff, the two integer-metric estimates. `normalizedPolicy`
supplies a single ratio across all components, sizes and tape lengths.
`bounds` specializes the primitive power and applies the replay driver.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TapePolicy

open Function Filter RunningTime RunningTime.Doubling RunningTime.RAM TwoPass
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {k T N e : ℕ} {C : ℝ}
  {policy : Cmd} {clock : ℕ → ℕ}

private theorem LawBound.mono {v : S → X} {G : RunningTime.Tape T → Rule X S}
    {R R' : ℝ} (h : LawBound v G R) (hr : R ≤ R') : LawBound v G R' := by
  obtain ⟨obs, p, rep, hc⟩ := h
  exact ⟨obs, p, rep, fun x hn ↦
    (hc x hn).trans (mul_le_mul_of_nonneg_right hr (opt_nonneg hn))⟩

/-- If the command switches to the two runs before the analytic threshold,
use their actual rule and pay the bounded initial-range estimate. -/
private theorem large_initial [Fintype X] (hk : 1 ≤ k) (hn : Fintype.card X ≤ k)
    (ht : (k + 1)^29 ≤ T) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (sites : Fin (Fintype.card X) ≃ X) (σ : Seed X k → Rule (X × ℝ) S) (M : Marker X S)
    (hm : Fintype.card S ≤ k) (g : Geometry X k) (h : k ≤ N) :
    LawBound v (large hk hn ht v f sites σ M) ((N : ℝ)^3) := by
  have obs : ObservableRule (virtualRule hk hn ht sites σ M) :=
    FiniteCoins.observable hk hn (FiniteCoins.levels_le hk) ht sites
      (fun d ↦ compose k M (σ (d 0)) (σ (d 1)))
  obtain ⟨q, hq⟩ := compressUniform _ obs
  refine ⟨observable_large v f hk hn ht sites σ M, q.map (repair v f), ?_,
    competitive_repair v f (initial_range hm g (Or.inl h) v q)⟩
  exact fun F ↦ hq (fun r ↦ F (repair v f r))

/-- The caller supplies the site enumeration used by the command. Numbering
of copies is external, so every placement and every numbering must work.
The same clock and command implement all components on every tape. -/
def Implementation (N e : ℕ) (C : ℝ) (policy : Cmd) (clock : ℕ → ℕ) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T),
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] (v : S → X)
      (hv : Surjective v), 0 < Fintype.card S → ∀ hm : Fintype.card S ≤ k,
      Geometry X k → ∀ f : S ≃ Fin (Fintype.card S),
      if k < N then Plays v f k policy (clock k) (small (T := T) v f)
      else ∃ (sites : Fin (Fintype.card X) ≃ X)
          (σ : Seed X k → Rule (X × ℝ) S) (M : Marker X S),
        Estimates hk e C v σ M ∧
        Plays v f k policy (clock k)
          (large hk ((Fintype.card_le_of_surjective v hv).trans hm) ht v f sites σ M)

/-- A single coefficient absorbs the initial range and the additive tape error.
No analytic threshold is required of the command's branch test. -/
theorem normalizedPolicy (hC : 0 ≤ C) (h : Implementation N e C policy clock) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k T : ℕ, 1 ≤ k → (k + 1)^29 ≤ T →
      NormalizedPolicy k T policy (clock k) (D * TwoPass.star k * ell k ^ (e + 1)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_small e)
  let D := max 1 (max (((max N b : ℕ) : ℝ)^3) (2 * (TwoPass.factor C e + 8)))
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro k T hk ht X S _ _ _ v hv hpos hm g f
  have hs := (scales hk).star_one
  have hl := (scales hk).ell_one
  have hi : ((max N b : ℕ) : ℝ)^3 ≤ D * TwoPass.star k * ell k ^ (e + 1) := by
    calc
      _ ≤ D := le_max_of_le_right (le_max_left _ _)
      _ ≤ D * TwoPass.star k := le_mul_of_one_le_right (by positivity) hs
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  have hrun := h k T hk ht v hv hpos hm g f
  split at hrun
  · rename_i hsmall
    have hsize := hsmall.le.trans (le_max_left N b)
    exact ⟨_, hrun, (small_law v f hm g hsize).mono hi⟩
  obtain ⟨sites, σ, M, he, play⟩ := hrun
  have hn := (Fintype.card_le_of_surjective v hv).trans hm
  refine ⟨_, play, ?_⟩
  by_cases hlarge : b ≤ k
  · apply (large_law v f hk hn ht sites σ M hm g hC he (hb k hlarge)).mono
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact le_max_of_le_right (le_max_right _ _)
  · exact (large_initial hk hn ht v f sites σ M hm g
      ((le_of_not_ge hlarge).trans (le_max_right N b))).mono hi

/-- Realizing these two rules with a polynomial clock and supplying the
integer primitive and marker bounds gives both targets. -/
theorem bounds (hp : Poly clock) (hC : 0 ≤ C) (h : Implementation N 12 C policy clock) :
    MatchingBound ∧ PolynomialMatchingBound := by
  obtain ⟨D, hD, hpolicy⟩ := normalizedPolicy hC h
  exact bounds_of_normalizedPolicy policy clock hp hD hpolicy

end OnlineMetricMatching.PathAllocation.TapePolicy
