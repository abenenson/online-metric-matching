module

public import OnlineMetricMatching.RunningTime.UniformCoins.JointTable

/-!
# Guide budgets for measurable implementations

The table of a measurable prefix optimizer obeys the same signed stop and
separation bounds as the reference selector. Only the optimizer property
enters the derivative estimates, so ties may follow the implementation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Offers
open Competition
variable {X : Type} [MetricSpace X] [Fintype X] {k j : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}
variable {S : Type} [Fintype S] {n : ℕ}

variable (hk : Space k X) (hn : Valid k u σ N) (v : S → X) (G : FamilyOfRules k N S)
  (hmG : ∀ t, ObservableRule (G t)) (hg : Optimal G hk hn v)
  (t : ↥(guides k)) (xs : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
  {P : Lottery (Sample k N)}

def outcome (ω : Sample k N) : World X S :=
  (colors ω,fun r ↦ G
    (if hr : r ∈ guides k then ⟨r,hr⟩ else ⟨1,by simp [guides]⟩) ω)

def report (G : FamilyOfRules k N S) (v : S → X) (t : ↥(guides k)) (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    (ω : Sample k N) := v ((G t ω).run x h i)

omit [MetricSpace X] [Fintype X] in
lemma target_outcome (t : ↥(guides k)) (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    (ω : Sample k N) : target t v x h i (outcome G ω) = report G v t x h i ω := by
  simp only [target,outcome,dite_eq_left t.property,report]

include hmG hg

lemma private_bound (hP : TableLaw G u σ P) (d : Private k) (f : X → ℝ)
    (he : ∀ (ω : Sample k N) x, ∃ b, ∀ z, θ u σ N t (update ω (.inr d) z) x =
      b + f x * clamp z) :
    P.mean (fun ω ↦ f (report G v t xs h i ω) - f (xs i)) ≤
      rate k 1 * step hk hn v t xs h i := by
  rw [hP _ (by
    intro ω ω' ha
    unfold report
    rw [ha.run t xs h])]
  have hm := θ_meas u σ N t
  have hl := θ_lip hk hn t
  let _ := Auxiliary.metric hk hn t
  exact Offers.fixed v xs h (hmG t) (hg t) rates_ge hm hl i (.inr d) f he

lemma signed_stop (hP : TableLaw G u σ P) :
    P.mean (fun ω ↦ Z k u σ t (report G v t xs h i ω) - Z k u σ t (xs i)) ≤
      rate k 1 * step hk hn v t xs h i :=
  private_bound hk hn v G hmG hg t xs h i hP (t,none) (Z k u σ t) (stop_line u σ t)

lemma correction_bound (hP : TableLaw G u σ P) (hj : j ∈ Scales.levels k) :
    P.mean (fun ω ↦ correction u σ t j (report G v t xs h i ω) -
      correction u σ t j (xs i)) ≤ rate k 1 * step hk hn v t xs h i :=
  private_bound hk hn v G hmG hg t xs h i hP (t,some ⟨j,hj⟩) (correction u σ t j)
    (tilt_line u σ t hj)

lemma selected_color (l : Groups k) (w : Sample k N → Fin (count N l))
    (hw : ∀ c ω, won u σ l c (xs i) ω ↔ w ω = c) :
    (∫ ω, slope u σ t l (w ω) ω (report G v t xs h i ω) -
      slope u σ t l (w ω) ω (xs i) ∂μ k N) ≤ rate k (count N l) * step hk hn v t xs h i := by
  have hm := θ_meas u σ N t
  have hl := θ_lip hk hn t
  have hd := colorTest hn t l
  let m := won u σ (N := N) l
  let g := slope u σ t (N := N) l
  let _ := Auxiliary.metric hk hn t
  exact Offers.winning v xs h (hmG t) (hg t) rates_ge hm hl i (axis (Private k) N l) m g hd w hw
    (Integration.rate_ge _) (fun _ ↦ le_rfl)

lemma gain_bound (hP : TableLaw G u σ P) (hj : j ∈ Scales.levels k) :
    P.mean (fun ω ↦ gain u σ t j (xs i) (report G v t xs h i ω) ω) ≤
      rate k (N j (group k u σ j (xs i))).count * step hk hn v t xs h i := by
  have he := selected_color hk hn v G hmG hg t xs h i (family u σ hj (xs i)) (chosen hn hj (xs i))
    (chosen_won hn hj (xs i))
  simp_rw [chosen_slope] at he
  rw [hP _ (by
    intro ω ω' ha
    simp only [gain,report,ha.run t xs h,sameCoin,paint,ha.win j hj])]
  exact he

lemma separation_cost (hP : TableLaw G u σ P) (hj : j ∈ Scales.levels k) :
    R j * p k u σ t j (xs i) * P.mean (fun ω ↦ ind
        (first k u σ N (colors ω) j (xs i) (report G v t xs h i ω))) ≤
      2 * (hingeCount k * rate k (N j (group k u σ j (xs i))).count + rate k 1) *
        step hk hn v t xs h i := by
  obtain ⟨d,hd,he⟩ := combined hk hn t (xs i) j
  rw [← P.mul]
  apply le_trans (P.mono fun ω ↦ he (report G v t xs h i ω) ω)
  rw [P.mul,P.add,P.mul,mul_assoc 2,add_mul,mul_assoc (hingeCount k : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ (correction_bound hk hn v G hmG hg t xs h i hP hj)
  apply (mul_le_mul_of_nonneg_left (gain_bound hk hn v G hmG hg t xs h i hP hj)
    (Nat.cast_nonneg d)).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (mul_nonneg (zero_le_one.trans (Integration.rate_ge _)) ((step_bounds hk hn v t xs h).2 i))

lemma split_bound (hP : TableLaw G u σ P) (hj : j ∈ Scales.levels k) :
    R j * P.mean (fun ω ↦ ind
        (first k u σ N (colors ω) j (xs i) (report G v t xs h i ω))) ≤
      derivativeLoss k * step hk hn v t xs h i / w k u σ t j (xs i) := by
  have he := (separation_cost hk hn v G hmG hg t xs h i hP hj).trans
    (mul_le_mul_of_nonneg_right (combined_loss hk.positive hn hj (xs i))
      ((step_bounds hk hn v t xs h).2 i))
  rw [le_div_iff₀ (w_pos ..)]
  apply le_of_mul_le_mul_left _ (a_pos k u j (xs i))
  unfold p at he
  linarith only [he]

theorem guide_budget (hP : TableLaw G u σ P) :
    GuideBudgetBound k u σ N v (P.map (outcome G)) (derivativeLoss k) := by
  intro r hr n xs h
  let t : ↥(guides k) := ⟨r,hr⟩
  obtain ⟨ht,hb⟩ := step_bounds hk hn v t xs h
  refine ⟨step hk hn v t xs h,ht,fun i ↦ ⟨hb i,?_,?_⟩⟩
  · intro j hj
    change R j * P.mean (fun ω ↦ ind (first k u σ N (colors ω) j (xs i)
      (target t v xs h i (outcome G ω)))) ≤ _
    simp_rw [target_outcome]
    exact split_bound hk hn v G hmG hg t xs h i hP hj
  change P.mean (fun ω ↦ Z k u σ t (target t v xs h i (outcome G ω)) -
    Z k u σ t (xs i)) ≤ _
  simp_rw [target_outcome]
  exact (signed_stop hk hn v G hmG hg t xs h i hP).trans
    (mul_le_mul_of_nonneg_right (singleton_loss hk.positive) (hb i))

end Offers

end OnlineMetricMatching.RunningTime
