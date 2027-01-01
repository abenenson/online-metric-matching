module

public import OnlineMetricMatching.EveryMetric

/-!
# Results of the v1 paper in order

For v2 see `PathAllocation.Statement`, `PathAllocation.Cost` (Theorem 1) and
`PathAllocation.PolynomialTime` (Theorem 2). All numbering below follows v1.

Theorem 1 of v1 gives one program for all metric spaces with a polynomial bound on total running time
and a bound on expected cost. The cost guarantee also appears separately
in the finite lottery model. Lemmas 2–14 follow in paper order.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.

A history is indexed newest first. The server map labels copies, so different
copies may have the same location. In the normalized argument, `Scales.K` and
`Scales.ell` denote K and Λ, while `SegmentGuides.K` is the rounded scale K̂.
The threshold is `u`, the offset is `σ`, and a turn is a `segment`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PaperResults

open Finset Function MeasureTheory SegmentGuides
open Scales (Space L ind)
open scoped Classical NNReal

/-- v1 Theorem 1. One program meets the total time bound on every tape and
the expected cost bound on every fixed feasible history. -/
theorem polynomialMatchingBound :
    ∃ (P : RunningTime.Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, RunningTime.Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) ^ (4 / 3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11) :=
  EveryMetric.polynomialMatchingBound

/-- v1 Theorem 1, expected cost. One algorithm works for every feasible history. -/
theorem matchingBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        Competitive v p (C * (10 + Real.log k) ^ (4 / 3 : ℝ) *
          (1 + Real.log (10 + Real.log k)) ^ 11) :=
  EveryMetric.matchingBound

variable {X S : Type} [MetricSpace X] [Fintype S] {k n : ℕ}

/-- Lemma 2. The hypothesis covers surjective placements of at most k copies
with positive distances in [1, 2^L]. Replay costs a factor 12 on occupied sites.
The second conclusion includes projection from the original space. -/
theorem replay_at_bounded_aspect {C : ℝ} (hc : 1 ≤ C) (h : Normalized k C)
    (v : Fin k → X) (hk : 1 ≤ k) :
    (Surjective v → ∃ p : Algorithm X (Fin k), Competitive v p (12 * C)) ∧
    ∃ p : Algorithm X (Fin k), Competitive v p (1 + 24 * C) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs : Normalized (Fintype.card (Fin k)) C := by simpa
  refine ⟨fun hv ↦ ?_, reduce_to_normalized v hc hs⟩
  let : Finite X := Finite.of_surjective v hv
  exact Local.reduce_occupied hv (normalized_reduction hs) (zero_le_one.trans hc)

section

open Integration
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
  {J : (ι → I) → ℝ} {M : ι → ℝ≥0}

/-- The coin laws live on ℝ. Projecting each draw onto [0,1] extends functions
of the cube without changing their values on the support. -/
def cube (ω : ι → ℝ) : ι → I := fun i ↦ Set.projIcc 0 1 zero_le_one (ω i)

/-- Partial derivative along the i-th coin line. -/
def coinDerivative (J : (ι → I) → ℝ) (i : ι) (ω : ι → ℝ) :=
  deriv (fun t ↦ J (cube (update ω i t))) (ω i)

omit [Fintype ι] [DecidableEq ι] in
private lemma cube_continuous : Continuous (cube (ι := ι)) :=
  continuous_pi fun i ↦ continuous_projIcc.comp (continuous_apply i)

variable (hl : ∀ i ω, LipschitzWith (M i) (fun t : I ↦ J (update ω i t)))

include hl in
private lemma cube_lipschitz : LipschitzWith (∑ i, M i) J := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let p (s : Finset ι) := fun i ↦ if i ∈ s then x i else y i
  have h (s : Finset ι) : dist (J (p s)) (J y) ≤ (↑(∑ i ∈ s, M i) : ℝ) * dist x y := by
    induction s using Finset.induction_on with
    | empty => simp [p]
    | @insert i s hi ih =>
      have he : p (insert i s) = update (p s) i (x i) := by
        ext j
        by_cases hj : j = i
        · simp [hj, p]
        simp [p, hj]
      have hy : update (p s) i (y i) = p s := by
        rw [← show p s i = y i by simp [p, hi], update_eq_self]
      have hi' := (hl i (p s)).dist_le_mul (x i) (y i)
      rw [← he, hy] at hi'
      rw [sum_insert hi, NNReal.coe_add, add_mul]
      exact (dist_triangle _ (J (p s)) _).trans (add_le_add
        (hi'.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (M i).coe_nonneg)) ih)
  simpa [p] using h univ

omit [Fintype ι] in
include hl in
private lemma line_lipschitz (i : ι) (ω : ι → ℝ) :
    LipschitzWith (M i) (fun t ↦ J (cube (update ω i t))) := by
  have he (t : ℝ) : cube (update ω i t) =
      update (cube ω) i (Set.projIcc 0 1 zero_le_one t) := by
    ext j
    by_cases hj : j = i <;> simp [cube, hj]
  simp_rw [he]
  simpa only [mul_one, comp_def] using
    (hl i (cube ω)).comp (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 by exact zero_le_one))

variable (hb : ∀ i, 1 ≤ b i) (hm : Measurable J) (hn : ∀ ω, 0 ≤ J ω)

include hb hl in
private lemma derivative_integrable (i : ι) : Integrable (coinDerivative J i) (law b) := by
  let _ := probability hb
  have hc : Continuous (uncurry (fun (ω : ι → ℝ) t ↦ J (cube (update ω i t)))) :=
    (cube_lipschitz hl).continuous.comp (cube_continuous.comp (continuous_update i))
  have hd : Measurable (coinDerivative J i) :=
    (measurable_deriv_with_param hc).comp (measurable_id.prodMk (measurable_pi_apply i))
  exact Integrable.of_bound hd.aestronglyMeasurable (M i)
    (ae_of_all _ fun ω ↦ norm_deriv_le_of_lipschitz (line_lipschitz hl i ω))

include hb hl hm hn in
private lemma upper_face (i : ι) (E : Set (ι → ℝ)) (he : MeasurableSet E)
    (hu : ∀ ω, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      (update ω i t ∈ E ↔ a < t)) :
    (∫ ω, E.indicator (coinDerivative J i) ω ∂law b) ≤
      b i * (∫ ω, E.indicator (J ∘ cube) ω ∂law b) +
      endpoint b i * ∫ ω, J (cube (update ω i 1)) ∂law b := by
  let _ := probability hb
  choose a ha hu' using hu
  -- A constant auxiliary price makes the axis test depend only on the event E.
  let d := linear (θ := fun _ (_ : Unit) ↦ 0) i (fun _ ↦ 0) (fun _ _ ↦ ⟨0, by simp⟩)
  let t : Test i (fun _ (_ : Unit) ↦ 0) (fun _ ω ↦ ω ∈ E) (fun _ _ ↦ 0) :=
    { d with
      lower := fun _ ↦ a
      event := fun _ ↦ he
      upper := fun _ ↦ hu'
      interval := fun _ ↦ ha }
  let D := t.draw hb
  let _ := D.probability
  have hv := D.independent.valid D.lines D.density_ac D.density_nn
    D.rate D.lower D.coeff D.cap
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (cube_lipschitz hl).continuous.continuousOn
  have hj : Tree.Observable (J ∘ cube) C := ⟨hm.comp cube_continuous.measurable,
    fun _ ↦ hn _, fun ω ↦ (le_abs_self _).trans (hC (cube ω) (Set.mem_univ _))⟩
  have h := hv.integrate () (hj.integrable (law b)) (derivative_integrable hl hb i)
    ((hj.comp D.face).integrable (law b)) hj.lo
    (fun ω ↦ (line_lipschitz hl i ω).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun ω ↦ ae_of_all _ fun z _ ↦ by
      simp [test, Guides.Joint.probe, Guides.Joint.turn, coinDerivative])
  rw [← integral_const_mul]
  simpa only [test, Guides.Joint.probe, Guides.Axis.charge, Guides.Axis.toll, Guides.Axis.tax,
    Guides.Axis.face, Guides.Joint.turn, Bool.false_eq_true, ↓reduceIte, one_mul, Integration.endpoint,
    Set.indicator, ind, ite_mul, zero_mul, mul_ite, mul_zero, comp_apply] using h

include hb hl hm hn in
/-- Lemma 3, equation (1). Choose a coordinate measurably from one family.
On every parallel line its winning interval may differ from an upper interval
on a null set. The face budget includes every coordinate of the cube. -/
theorem winning_intervals {α : Type} [Fintype α] (e : α ↪ ι)
    (w : (ι → I) → α) (hw : ∀ j, MeasurableSet {ω | w ω = j})
    (hu : ∀ j ω, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      (w (cube (update ω (e j) t)) = j ↔ a < t))
    {β : ℝ} (hr : ∀ j, b (e j) = β) :
    (∫ ω, coinDerivative J (e (w (cube ω))) ω ∂law b) ≤
      β * ((∫ ω, J (cube ω) ∂law b) +
        ∑ i, Integration.endpoint b i * ∫ ω, J (cube (update ω i 1)) ∂law b) := by
  let _ := probability hb
  let E (j : α) := {ω : ι → ℝ | w (cube ω) = j}
  have he (j) : MeasurableSet (E j) := cube_continuous.measurable (hw j)
  have hadd (F : α → (ι → ℝ) → ℝ) (ω : ι → ℝ) :
      ∑ j, (E j).indicator (F j) ω = F (w (cube ω)) ω := by
    simp [E, Set.indicator]
  have hD (j) (_ : j ∈ univ) := (derivative_integrable hl hb (e j)).indicator (he j)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (cube_lipschitz hl).continuous.continuousOn
  have hJ : Integrable (J ∘ cube) (law b) :=
    Integrable.of_bound (hm.comp cube_continuous.measurable).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC (cube ω) (Set.mem_univ _))
  have h := sum_le_sum (s := univ) fun j _ ↦ upper_face hl hb hm hn (e j) (E j) (he j) (hu j)
  rw [← integral_finsetSum _ hD, sum_add_distrib] at h
  simp only [hadd (fun j ↦ coinDerivative J (e j)), hr] at h
  rw [← mul_sum, ← integral_finsetSum _ (fun j _ ↦ hJ.indicator (he j))] at h
  simp only [hadd (fun _ ↦ J ∘ cube), comp_apply] at h
  refine h.trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hβ : 1 ≤ β := (hb _).trans_eq (hr (w (cube 0)))
  let F (i : ι) := Integration.endpoint b i * ∫ ω, J (cube (update ω i 1)) ∂law b
  have hp (i) : 0 ≤ F i :=
    mul_nonneg (endpoint_nn hb i) (integral_nonneg fun _ ↦ hn _)
  change ∑ j, F (e j) ≤ β * ∑ i, F i
  refine le_trans ?_ (le_mul_of_one_le_left (sum_nonneg fun i _ ↦ hp i) hβ)
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hp i

include hb hl hm hn in
/-- Lemma 3, fixed coordinate. Only the weighted upper face of i is needed. -/
theorem fixed_coordinate (i : ι) :
    (∫ ω, coinDerivative J i ω ∂law b) ≤
      b i * (∫ ω, J (cube ω) ∂law b) +
      Integration.endpoint b i * ∫ ω, J (cube (update ω i 1)) ∂law b := by
  simpa using upper_face hl hb hm hn i Set.univ MeasurableSet.univ
    (fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, ae_of_all _ fun _ ht ↦ iff_of_true trivial ht.1⟩)

end

section
variable [Fintype X] {u : ℝ} {σ : Offset k} {N : Nets X} {z : Colors}

/-- Lemma 4. The same finite threshold lottery preserves the uniform threshold
tests and bounds expected growth variation on every fixed edge. -/
theorem growth_and_variation (hk : Space k X) :
    (∀ (u : ℝ) (x : X) (j : ℕ), G 6 j x / 2 ≤ a k u j x ∧ a k u j x ≤ G 7 j x) ∧
    (∀ x : X, (∑ j ∈ Scales.levels k, G 7 j x) ≤ 70 * K k) ∧
    ∃ P : Lottery ℝ, SharedLaw k X P ∧
      ∀ x y : X, P.mean (fun u ↦ T k u x y) ≤ 71680 * K k * dist x y := by
  obtain ⟨P, hP⟩ := shared_law k X
  exact ⟨fun u x j ↦ ⟨by linarith [a_lower hk u j x], a_upper k u j x⟩,
    G_sum hk 7 le_rfl, P, hP, variation hk hP⟩

/-- Lemma 5. The image of the split indices counts the turns at a site.
There are at most ν = 1 + ⌈L/m⌉ turns. Each uses at most a logarithmic
multiple of the period in splits. -/
theorem turn_length_and_count (hk : Space k X) (u : ℝ) (σ : Offset k) (x : X) :
    ((Scales.levels k).image (fun j ↦ ordinal k u σ j x)).card ≤ 1 + ⌈L k / m k⌉₊ ∧
    ∀ r, ((segment k u σ r x).card : ℝ) ≤ 1200 * Scales.ell k * m k := by
  constructor
  · have h : (Scales.levels k).image (fun j ↦ ordinal k u σ j x) ⊆ guides k := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := mem_image.mp hr
      exact ordinal_mem σ u j x
    simpa [guides, Nat.card_Icc] using card_le_card h
  intro r
  exact (segment_length hk u σ r x).trans (mul_le_mul_of_nonneg_right
    (by linarith [lengthLoss_le k, Online.scale_log hk.positive]) (m_pos k).le)

private lemma start_le {j r : ℕ} {x y : X} (h : together k u σ N z j x y)
    (hx : j ∈ segment k u σ r x) : U k u σ r x ≤ U k u σ r y := by
  have htop := segment_mem.mp (U_mem (show present k u σ r x from ⟨j, hx⟩))
  have hh : together k u σ N z (U k u σ r x) x y :=
    fun i hi hi' ↦ h i hi (lt_of_le_of_lt (le_U hx) hi')
  exact le_U (segment_mem.mpr ⟨htop.1, (ordinal_eq hh).symm.trans htop.2⟩)

/-- Lemma 6. The palette of each group obeys the size and separation
requirements in `Valid`. Every admissible choice gives the same guarantees. -/
theorem node_geometry (hk : Space k X) (u : ℝ) (σ : Offset k) :
    (∃ N : Nets X, Valid k u σ N) ∧
    ∀ N : Nets X, Valid k u σ N → ∀ z : Colors,
      (∀ x, child k u σ N z 0 x = {x}) ∧
      (∀ j ≤ L k, ∀ x y, together k u σ N z j x y →
        dist x y ≤ 8 * R j ∧ ordinal k u σ j x = ordinal k u σ j y ∧
        U k u σ (ordinal k u σ j x) x = U k u σ (ordinal k u σ j y) y) ∧
      ∀ j x y, first k u σ N z j x y →
        (group k u σ j x, paint k u σ N z j x) ≠
        (group k u σ j y, paint k u σ N z j y) := by
  refine ⟨nets_exist hk u σ, fun N hn z ↦ ⟨singleton_child hk hn z, ?_,
    fun _ _ _ hf ↦ first_coin_ne hk hn hf⟩⟩
  intro j hj x y h
  refine ⟨node_dist hk hn z hj h, ordinal_eq h, ?_⟩
  rw [← ordinal_eq h]
  have rev : together k u σ N z j y x := fun i hi hji ↦ (h i hi hji).symm
  exact le_antisymm (start_le h (segment_mem.mpr ⟨hj, rfl⟩))
    (start_le rev (segment_mem.mpr ⟨hj, (ordinal_eq h).symm⟩))

/-- Lemma 7. The tree is fixed before the private rule is drawn.
The weight uses the rate 1 + ln N at each descendant depth. -/
theorem local_tree_cost (H : Tree.Hierarchy X) (v : S → X) (hd : H.Diameters 8) :
    ∃ p : Algorithm X S, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
      expected v p x h ≤ 32 * ∑ j ∈ range (H.J + 1), ∑ u ∈ H.below (j + 1) univ,
        2 ^ j * H.weight j u * H.excess v x j u := by
  obtain ⟨p, hp⟩ := H.tree_rule v (by norm_num) hd
  refine ⟨p, fun x h ↦ ?_⟩
  rw [← H.bill_levels v x]
  simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hp x h

open Online

/-- Lemma 8. The path sum uses the very same weight as Lemma 7.
Its coefficient is 20 times the square of the cubic depth loss. -/
theorem path_below_cut (hk : Space k X) (hn : Valid k u σ N) (z : Colors)
    (x : X) {c : ℕ} (hc : cut k u σ c x) :
    let H := tree (geometry hk hn z)
    (∑ j ∈ range c, 2 ^ j * H.weight j (H.cell (j+1) x)) ≤
      20 * (16 * (q k + 1 : ℝ) ^ 3) ^ 2 * (m k ^ 2 * R c) ∧
    pathLoss k ≤ 10 ^ 11 * Scales.ell k ^ 6 := by
  refine ⟨tree_path hk (geometry hk hn z) hc, ?_⟩
  have h := factor_bound hk.positive
  unfold guideFactor at h
  linarith [path_nn k]

/-- Lemma 9. The residue average is taken with the threshold fixed. -/
theorem mean_weight (hk : Space k X) (u : ℝ) (j : ℕ) (hj : j ∈ Scales.levels k) (x : X) :
    offsetMean k (fun σ ↦ ∑ r ∈ guides k, w k u σ r j x) ≤ 11 * m k :=
  mean_sum_weight_le hk u j hj x

/-- Lemma 10. The influence 2^κ is the radius of the largest changed protecting
endpoint before clipping, or zero when no such endpoint exists. -/
theorem growth_at_disagreement (k : ℕ) (u : ℝ) (x y : X) :
    m k ^ 2 * influence k u x y ≤ 2 * T k u x y ∧
    ∀ (σ : Offset k) (j : ℕ), j ∈ Scales.levels k →
      ((¬ (cut k u σ j x ↔ cut k u σ j y)) ∨ ordinal k u σ j x ≠ ordinal k u σ j y) →
      R j ≤ influence k u x y ∧ R j * max (a k u j x) (a k u j y) ≤ 2 * T k u x y :=
  ⟨influence_le k u x y, fun σ j hj ↦ SegmentGuides.growth_at_disagreement k u σ j hj x y⟩

/-- Lemma 11. Sum the guide distances on a fixed edge, averaging over the
shared threshold and the uniform residue. -/
theorem sum_guideDist_le (hk : Space k X) {P : Lottery ℝ} (hp : SharedLaw k X P)
    {B : Family k X} (hB : ∀ u σ, Valid k u σ (B u σ)) (x y : X) :
    (∑ r ∈ guides k, P.mean (fun u ↦ offsetMean k (fun σ ↦
      guideDist k u σ (B u σ) r x y))) ≤ 10^12 * Scales.ell k ^ 2 * m k * K k * dist x y :=
  SegmentGuides.sum_guideDist_le hk (variation hk hp) hB x y

end

section

open Guides

variable [Fintype X]

/-- Lemma 12. On one coin line, extend the prices constantly past the
endpoints. A single rule at each price realizes nested optimal sets for
every prefix. Contact gives the derivative even in the presence of ties. -/
theorem prefix_optimum_derivative (s : S → X) (θ : ℝ → X → ℝ)
    (hs : ∀ z ∈ Set.Icc (0 : ℝ) 1, LipschitzWith 1 (θ z))
    {M : ℝ≥0} (hl : ∀ y, LipschitzWith M (fun z ↦ θ z y)) :
    ∃ G : ℝ → Rule X S, (∀ z, Guide s (θ z) (G z)) ∧
      ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
        (∀ z ∈ Set.Icc (0 : ℝ) 1, (∀ i, 0 ≤ progress s (θ z) x h i) ∧
          (∑ i, progress s (θ z) x h i) ≤ 2 * opt s x) ∧
        ∀ i, AbsolutelyContinuousOnInterval (fun z ↦ progress s (θ z) x h i) 0 1 ∧
          ∀ᵐ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
            deriv (fun t ↦ progress s (θ t) x h i) z =
              deriv (fun t ↦ θ t (s ((G z).run x h i))) z - deriv (fun t ↦ θ t (x i)) z := by
  have hg (z) : Guide s (θ z) (Prefix.select s (θ z)) := Prefix.select_guide s (θ z)
  refine ⟨fun z ↦ Prefix.select s (θ z), hg, ?_⟩
  intro n x h
  refine ⟨fun z hz ↦ ⟨progress_nonneg s _ x h (hs z hz), sum_progress_le s _ x h (hs z hz)⟩,
    fun i ↦ ⟨progress_ac s x h hl i, ?_⟩⟩
  have hd : ∀ᵐ z : ℝ, ∀ y, DifferentiableAt ℝ (fun t ↦ θ t y) z :=
    ae_all_iff.mpr fun y ↦ (hl y).ae_differentiableAt_real
  refine progress_slope s x h hl hg (d := fun z y ↦ deriv (fun t ↦ θ t y) z) ?_ i
  filter_upwards [hd] with z hz _ y
  exact (hz y).hasDerivAt

end

section

open Competition

variable [Fintype X] {u : ℝ} {σ : Offset k} {N : Nets X}

/-- Lemma 13. The shared sample works for all histories. The budget
`step` includes the expected increment and all its weighted upper faces.
It pays for both first separation and the signed change in stopping price. -/
theorem separation_and_stop (hk : Space k X) (hn : Valid k u σ N) (v : S → X) :
    ∃ P : Lottery (Sample k N), Sampled hk hn v P ∧
      ∀ (t : ↥(guides k)) {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
        (∑ i, step hk hn v t x h i) ≤ 4 * Guides.guideOpt (guideDist k u σ N t) v x ∧
        ∀ i, 0 ≤ step hk hn v t x h i ∧
          (∀ j ∈ Scales.levels k, R j * P.mean (fun ω ↦ ind
            (first k u σ N (colors ω) j (x i) (recommendation hk hn v t x h i ω))) ≤
              10^5 * Scales.ell k ^ 2 * step hk hn v t x h i / w k u σ t j (x i)) ∧
          P.mean (fun ω ↦ Z k u σ t (recommendation hk hn v t x h i ω) - Z k u σ t (x i)) ≤
            10^5 * Scales.ell k ^ 2 * step hk hn v t x h i := by
  obtain ⟨P,hP⟩ := Competition.project hk hn v
  refine ⟨P, hP, ?_⟩
  intro t n x h
  obtain ⟨ht,hb⟩ := step_bounds hk hn v t x h
  refine ⟨ht, fun i ↦ ⟨hb i, fun _ hj ↦ split_bound hk hn v t x h i hP hj, ?_⟩⟩
  exact (signed_stop hk hn v t x h i hP).trans
    (mul_le_mul_of_nonneg_right (singleton_loss hk.positive) (hb i))

end

section

open Online

variable [Fintype X] {u : ℝ} {σ : Offset k} {N : Nets X} {z : Colors}

/-- Equation (18). Fix all recommendations and the hierarchy. Only the
private tree rule is averaged. The bill counts excess after redirection. -/
theorem redirected_cost (hk : Space k X) (hn : Valid k u σ N) (z : Colors)
    (s : S → X) (p : ℕ → Rule X S) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    let g := geometry hk hn z
    let H := tree g
    let v := transform s p k u σ N z x h
    expected s (play s p g) x h ≤
      (∑ i, dist (x i) (v i)) + 32 * H.bill s v (H.J + 1) univ := by
  let g := geometry hk hn z
  let v := transform s p k u σ N z x h
  let T := (tree g).tree_rule s (by norm_num) (diameters g)
  change T.choose.mean (fun d ↦ cost s x ((serve s p k u σ N z d).run x h)) ≤ _
  apply le_trans (b := T.choose.mean (fun d ↦ (∑ i, dist (x i) (v i)) + cost s v (d.run v h)))
  · apply Lottery.mono
    intro d
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ dist_triangle _ (v i) _
  rw [Lottery.add, Lottery.const]
  rw [show (32 : ℝ) = 4 * 8 by norm_num]
  exact add_le_add le_rfl (T.choose_spec v h)

/-- Lemma 14, equation (19). Each guide uses its whole injection from the
original requests. Its charge consists of travel and the two end payments. -/
theorem redirection_charges (hk : Space k X) (hn : Valid k u σ N) (z : Colors)
    (s : S → X) (p : ℕ → Rule X S) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    let H := tree (geometry hk hn z)
    let v := transform s p k u σ N z x h
    (∑ i, dist (x i) (v i)) + 32 * H.bill s v (H.J + 1) univ ≤
      ∑ i, guideFactor k * ∑ r ∈ guides k,
        let y := targets s p x h i r
        travel k u σ N z r (x i) y + upper k u σ N z r (x i) y + lower k u σ N z r (x i) y := by
  let g := geometry hk hn z
  let v := transform s p k u σ N z x h
  have hr : ∀ r, Injective ((p r).run x h) := fun _ ↦ Rule.legal ..
  dsimp only
  rw [show (32 : ℝ) = 4 * 8 by norm_num]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (reference_bound (tree g) (ordinal k u σ) s v _ hr
      (fun j hj x y he ↦ g.shared j hj x y ((together_iff g).mpr he))) (by norm_num))) ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ step hk g (x i) (targets s p x h i)

/-- Equation (20). Sum the first separation estimates above either endpoint. -/
theorem endpoint_charge {r : ℕ} {v : S → X} {x : Fin n → X}
    {h : n ≤ Fintype.card S} {i : Fin n} {P : Lottery (World X S)} {b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hf : ∀ j ∈ Scales.levels k,
      R j * P.mean (fun o ↦ ind (first k u σ N o.1 j (x i) (target r v x h i o))) ≤
        C * b / w k u σ r j (x i)) :
    ∀ c ∈ positions k, endpoint k u σ r c (x i) →
      P.mean (fun o ↦ m k ^ 2 * R c * ind (separatedAbove k u σ N o.1 c (x i)
        (target r v x h i o))) ≤ (q k + 2 : ℝ) * C * b :=
  endpoint_charge_le hb hC hf

/-- Equation (21). The lower payment is nonnegative for every guide and
equals the destination stop price whenever that guide has an eligible split. -/
theorem stop_payment (hk : Space k X) (hn : Valid k u σ N) (z : Colors)
    (r : ℕ) (x y : X) :
    0 ≤ lower k u σ N z r x y ∧
    ∀ j ∈ segment k u σ r x, first k u σ N z j x y → lower k u σ N z r x y = Z k u σ r y := by
  refine ⟨lower_nn (geometry hk hn z), ?_⟩
  intro j hj hf
  have hs : separatedAbove k u σ N z (D k u σ r x) x y := ⟨j, hf.1, D_le hj, hf⟩
  simp [lower, ind, hs]

end

end OnlineMetricMatching.PaperResults
