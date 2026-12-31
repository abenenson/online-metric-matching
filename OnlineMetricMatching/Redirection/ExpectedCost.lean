module

public import OnlineMetricMatching.Redirection.GuideBudget
public import OnlineMetricMatching.Redirection.PrivateService
public import OnlineMetricMatching.Redirection.FiniteLotteries

/-!
# Averaging the cost over the shared geometry

Choose the threshold and residue once, then sample the joint guides and
a fresh tree rule. Use the original optimal injection in every guide metric.
The guide distance estimate bounds the sum for each pair, using the same randomness
across histories.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

open Redirection (combineWith combineWith_mean)
variable [Fintype S] {n : ℕ} {C E : ℝ} {P : Lottery ℝ} {B : Family k X}

def auxiliaryFactor (k : ℕ) (C : ℝ) := guideFactor k * (tollFactor k * C * 4)

lemma guideFactor_nn (k : ℕ) : 0 ≤ guideFactor k := by
  have := path_nn k
  unfold guideFactor
  positivity

lemma aux_nn (k : ℕ) (hC : 0 ≤ C) : 0 ≤ auxiliaryFactor k C :=
  mul_nonneg (guideFactor_nn k) (by unfold tollFactor lengthLoss; positivity)

theorem fixed_offset (hk : Space k X) (hn : Valid k u σ N) (v : S → X)
    (hC : 0 ≤ C) (hd : ∃ p, GuideBudgetBound k u σ N v p C) :
    ∃ A : Algorithm X S, ∀ {n : ℕ} (s : Fin n → X) (h : n ≤ Fintype.card S),
      expected v A s h ≤ auxiliaryFactor k C *
        ∑ r ∈ guides k, Guides.guideOpt (guideDist k u σ N r) v s := by
  obtain ⟨p,hp⟩ := hd
  let a := fun o : World X S ↦ play v o.2 (geometry hk hn o.1)
  refine ⟨combineWith p a,?_⟩
  intro n s h
  rw [expected,combineWith_mean]
  apply (p.mono fun o ↦ play_bound v o.2 s h hk (geometry hk hn o.1)).trans
  simp only [← mul_sum,Lottery.mul]
  rw [auxiliaryFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (guideFactor_nn k)
  unfold total
  simp only [mean_sum]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun r hr ↦ guide_total hk hC hp hr s h

def offsets (k : ℕ) : Lottery (Offset k) where
  Coin := Offset k
  prob _ := (m k)⁻¹
  nonneg _ := (inv_pos.mpr (m_pos k)).le
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (m_pos k).ne'
  draw := id

lemma offset_expectation (f : Offset k → ℝ) : (offsets k).mean f = offsetMean k f := by
  simp only [Lottery.mean,offsets,id,← mul_sum,offsetMean,div_eq_mul_inv]
  exact mul_comm ..

lemma offline (hd : GuideDistanceBound k P B E) (v : S → X) (s : Fin n → X) (h : n ≤ Fintype.card S) :
    P.mean (fun u ↦ (offsets k).mean fun σ ↦ ∑ r ∈ guides k,
      Guides.guideOpt (guideDist k u σ (B u σ) r) v s) ≤ E * m k * K k * opt v s := by
  obtain ⟨a,ha,he,_⟩ := exists_optimal v s h
  apply le_trans (b := P.mean (fun u ↦ (offsets k).mean fun σ ↦
    ∑ r ∈ guides k, ∑ i, guideDist k u σ (B u σ) r (s i) (v (a i))))
  · exact P.mono fun u ↦ (offsets k).mono fun σ ↦ sum_le_sum fun r _ ↦
      csInf_le (Set.toFinite _).bddBelow ⟨a,ha,rfl⟩
  simp only [mean_sum,offset_expectation]
  rw [sum_comm,← he,cost,mul_sum]
  exact sum_le_sum fun i _ ↦ hd _ _

theorem from_guides (hk : Space k X) (v : S → X) (hC : 0 ≤ C)
    (hn : ∀ u σ, Valid k u σ (B u σ)) (hd : GuideDistanceBound k P B E)
    (hg : ∀ u σ, ∃ p, GuideBudgetBound k u σ (B u σ) v p C) :
    ∃ A : Algorithm X S, Competitive v A (auxiliaryFactor k C * E * m k * K k) := by
  let A := fun u σ ↦ fixed_offset hk (hn u σ) v hC (hg u σ)
  refine ⟨combineWith P (fun u ↦ combineWith (offsets k) fun σ ↦ (A u σ).choose),?_⟩
  intro n s h
  simp only [expected,combineWith_mean]
  apply (P.mono fun u ↦ (offsets k).mono fun σ ↦ (A u σ).choose_spec s h).trans
  simp only [Lottery.mul]
  apply (mul_le_mul_of_nonneg_left (offline hd v s h) (aux_nn k hC)).trans
  exact le_of_eq (by ring)

end OnlineMetricMatching.SegmentGuides.Online
