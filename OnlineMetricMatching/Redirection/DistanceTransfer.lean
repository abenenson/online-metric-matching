module

public import OnlineMetricMatching.Redirection.PeriodBound
public import OnlineMetricMatching.GrowthAndCuts.GrowthVariation
public import OnlineMetricMatching.SplitCompetition.GroupNets
public import OnlineMetricMatching.DistanceReduction.Rescaling
public import OnlineMetricMatching.Redirection.FiniteLotteries

/-!
# Transfer to general placements

Use the finite threshold lottery and a net for each geometry to apply
the distance and recommendation estimates. Distance reduction then gives one
algorithm per placement, chosen before the first request. In `explicit_ratio`
the ambient metric may be infinite because the reduction projects requests
to the finite set of occupied sites. The later results `explicit_bound` and
`finish` assume a finite metric space.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {k : ℕ} {C E : ℝ}

/-- The two guide estimates at a fixed capacity, with their absolute losses. -/
structure GuideEstimates (k : ℕ) (C E : ℝ) : Prop where
  derivative : quadratic k C
  distance : quadratic k E
  pairs : ∀ {X : Type} [MetricSpace X] [Fintype X], Space k X →
    ∀ {P : Lottery ℝ} {B : Family k X}, GrowthVariationBound (X := X) k P 71680 →
      (∀ u σ, Valid k u σ (B u σ)) → GuideDistanceBound k P B E
  offers : ∀ {X S : Type} [MetricSpace X] [Fintype X] [Fintype S], Space k X →
    ∀ {u : ℝ} {σ : Offset k} {N : Nets X}, Valid k u σ N → ∀ v : S → X,
      ∃ P, GuideBudgetBound k u σ N v P C

theorem normalized (hk : 1 ≤ k) (h : GuideEstimates k C E) :
    Normalized k (1 + auxiliaryFactor k C * E * m k * K k) := by
  intro X S _ _ _ s hs hS hx
  let := Fintype.ofFinite X
  have he : OnlineMetricMatching.levels k = L k := by
    rw [levels_eq,L,logb,← mul_div_assoc]
  have hX : Space k X := by
    refine ⟨hk,(Fintype.card_le_of_surjective s hs).trans hS,fun x y h ↦ (hx x y h).1,?_⟩
    intro x y
    by_cases hy : x = y
    · rw [hy,dist_self]; positivity
    rw [← he]
    exact (hx x y hy).2
  obtain ⟨P,hP⟩ := exists_growth_lottery hX
  choose B hB using nets_exist hX
  obtain ⟨p,hp⟩ := from_guides hX s h.derivative.1 hB (h.pairs hX hP hB)
    (fun u σ ↦ h.offers hX (hB u σ) s)
  exact ⟨p,Redirection.extend hp (le_add_of_nonneg_left zero_le_one)⟩

theorem explicit_ratio (hk : 1 ≤ k) (h : GuideEstimates k C E)
    {X : Type} [MetricSpace X] (v : Fin k → X) :
    ∃ p : Algorithm X (Fin k), Competitive v p
      (10 ^ 57 * Scales.K k ^ (4/3 : ℝ) * Scales.ell k ^ 11) := by
  have hl := aux_nn k h.derivative.1
  have hd := h.distance.1
  have hm := m_pos k
  have := K_pos k
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨p,hp⟩ := reduce_to_normalized v
    (le_add_of_nonneg_right (by positivity : 0 ≤ auxiliaryFactor k C * E * m k * K k))
    (by rw [Fintype.card_fin]; exact normalized hk h)
  exact ⟨p,Redirection.extend hp (ratio_bound hk h.derivative h.distance)⟩

variable (estimates : ∀ k, ∃ C E, GuideEstimates k C E)
include estimates

theorem explicit_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] [Finite X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        Competitive v p (C * (10 + log k) ^ (4/3 : ℝ) * (1 + log (10 + log k)) ^ 11) := by
  refine ⟨10 ^ 57,by positivity,?_⟩
  intro X _ _ k hk v
  obtain ⟨C,E,h⟩ := estimates k
  exact explicit_ratio hk h v

theorem finish : MatchingBound (4/3) := by
  refine ⟨10 ^ 57,by positivity,?_⟩
  intro X _ _ k hk v
  obtain ⟨C,E,h⟩ := estimates k
  obtain ⟨p,hp⟩ := explicit_ratio hk h v
  refine ⟨p,Redirection.extend hp ?_⟩
  change _ ≤ 10 ^ 57 * Scales.K k ^ (4/3 : ℝ) * Scales.ell k ^ (10 ^ 57 : ℝ)
  have := Scales.K_pos hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (Scales.ell_ge hk) (by norm_num)

end OnlineMetricMatching.SegmentGuides.Online
