module

public import OnlineMetricMatching.RunningTime.UniformCoins.UniformGuideBudget
public import OnlineMetricMatching.Redirection.ExpectedCost

/-!
# Integrating the charge on a uniform guide tape

The total charge depends on a finite set of winner and response events.
A conditional private cost bounded by this charge can therefore be integrated
on the guide tape without a selector or a sampled table in the program.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

lemma finite_observable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] (ν : Measure Ω) [IsFiniteMeasure ν]
    {c : Ω → A} (hm : Measurable c) {f : Ω → ℝ}
    (hf : ∀ ω z, c ω = c z → f ω = f z) : Integrable f ν := by
  let b := fun a ↦ if h : ∃ ω, c ω = a then f h.choose else 0
  have he : f = fun ω ↦ ∑ a, {z | c z = a}.indicator (fun _ ↦ b a) ω := by
    funext ω
    simp only [Set.indicator,Set.mem_ofPred_eq,sum_ite_eq,mem_univ,ite_true]
    have h : ∃ z, c z = c ω := ⟨ω,rfl⟩
    rw [show b (c ω) = f h.choose from dite_eq_left h]
    exact hf _ _ h.choose_spec.symm
  rw [he]
  exact integrable_finsetSum _ fun a _ ↦
    (integrable_const _).indicator (hm (measurableSet_singleton a))

namespace Offers
open Competition
variable {X : Type} [MetricSpace X] [Fintype X] {k j : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}
variable {S : Type} [Fintype S] {n : ℕ}
open Online

def charge (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (v : S → X)
    (s : Fin n → X) (h : n ≤ Fintype.card S) (o : World X S) :=
  ∑ i, guideFactor k * total k u σ N o.1 (targets v o.2 s h i) (s i)

variable (G : FamilyOfRules k N S) (v : S → X) (s : Fin n → X) (h : n ≤ Fintype.card S)

lemma charge_agree (ω z : Sample k N) (ha : EqualAnswers G u σ ω z) :
    charge k u σ N v s h (outcome G ω) = charge k u σ N v s h (outcome G z) := by
  have ht (j : ℕ) (x y : X) :
      first k u σ N (colors ω) j x y ↔ first k u σ N (colors z) j x y := by
    have hq (l : ℕ) (hl : l ∈ levels k) (x : X) :
        label k u σ N (colors ω) l x = label k u σ N (colors z) l x := by
      rw [label,label,ha.win l hl]
    by_cases hj : j ∈ levels k
    · simp +contextual only [first,together,hq _ hj,hq]
    simp [first,hj]
  simp only [charge,total,targets,outcome,ha.run _ s h,toll,travel,upper,lower,separatedAbove,ht]

theorem conditional_charge (hk : Space k X) (hn : Valid k u σ N)
    (hm : ∀ t, ObservableRule (G t)) (hg : Optimal G hk hn v)
    {T : ℕ} (e : Coord k N (Private k) ↪ Fin T) (f : Tape T → ℝ)
    (hf : ∀ᵐ ω ∂tapeLaw T, 0 ≤ f ω ∧ f ω ≤ charge k u σ N v s h
      (outcome G (drawBlock e rates ω))) :
    (∫ ω, f ω ∂tapeLaw T) ≤ auxiliaryFactor k (derivativeLoss k) *
        ∑ r ∈ guides k, Guides.guideOpt (guideDist k u σ N r) v s := by
  obtain ⟨P,hP⟩ := project_table G hm u σ
  have hb := guide_budget hk hn v G hm hg hP
  have hi := finite_observable (tapeLaw T)
    ((answers_meas G hm u σ).comp (guideBlock_law e).measurable)
    (f := fun ω ↦ charge k u σ N v s h (outcome G (drawBlock e rates ω))) (by
      intro ω z he
      apply charge_agree
      apply agree_of_ask
      intro a
      simpa [answers] using congrFun he a)
  apply (integral_mono_of_nonneg (hf.mono fun _ a ↦ a.1) hi (hf.mono fun _ a ↦ a.2)).trans
  rw [← tape_mean G hm hP e _ (charge_agree G v s h)]
  change (P.map (outcome G)).mean (charge k u σ N v s h) ≤ _
  unfold charge
  simp only [← mul_sum,Lottery.mul]
  rw [auxiliaryFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (guideFactor_nn k)
  unfold total
  simp only [Online.mean_sum]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun r hr ↦ guide_total hk (by unfold derivativeLoss; positivity) hb hr s h

end Offers

end OnlineMetricMatching.RunningTime
