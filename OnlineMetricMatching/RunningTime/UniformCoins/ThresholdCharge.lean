module

public import OnlineMetricMatching.RunningTime.UniformCoins.FreshBlock
public import OnlineMetricMatching.GrowthAndCuts.GrowthVariation
public import OnlineMetricMatching.GuideCosts.ExpectedDistance

/-!
# A measurable envelope for the shared threshold

The spatial estimate holds for every valid family at each threshold.
Only the growth variation in the upper bound has to be integrated. Its
finite pass table transfers this integral exactly to the shared law, so
nets need no stability assumption across equal tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k t : ℕ}

def allowance (k : ℕ) (u : ℝ) (x y : X) :=
  818 * m k * K k * dist x y + 30008 * Scales.ell k ^ 2 * m k * T k u x y

def thresholdTable (k : ℕ) (X : Type) [MetricSpace X] [Fintype X]
    (u : ℝ) (a : ↥(levels k) × ↥(classes k) × X) : Bool :=
  if pass u a.1 a.2.1 a.2.2 then true else false

lemma table_meas (k : ℕ) (X : Type) [MetricSpace X] [Fintype X] :
    Measurable (thresholdTable k X) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (pass_meas ..) measurable_const measurable_const

lemma allowance_eq (x y : X) {u v : ℝ}
    (he : ∀ j ∈ levels k, ∀ b ∈ classes k, ∀ a : X, pass u j b a ↔ pass v j b a) :
    allowance k u x y = allowance k v x y := by
  have ha (j : ℕ) (hj : j ∈ levels k) (z : X) : a k u j z = a k v j z := by
    have hp : passing k u j z = passing k v j z :=
      filter_congr fun b hb ↦ he j hj b hb z
    rw [a,a,index,index,hp]
  have ht : T k u x y = T k v x y := by
    unfold T
    exact sum_congr rfl fun j hj ↦ by rw [ha j hj,ha j hj]
  rw [allowance,allowance,ht]

lemma allowance_integrable (i : Fin t) (x y : X) :
    Integrable (fun ω ↦ allowance k (clamp (ω i)) x y) (tapeLaw t) := by
  apply finite_observable _ ((table_meas k X).comp (threshold_law i).measurable)
  intro ω z he
  apply allowance_eq
  intro j hj b hb a
  simpa [thresholdTable] using congrFun he (⟨j,hj⟩,⟨b,hb⟩,a)

lemma allowance_mean (hk : Space k X) (i : Fin t) (x y : X) :
    (∫ ω, allowance k (clamp (ω i)) x y ∂tapeLaw t) ≤ distanceLoss k * m k * K k * dist x y := by
  obtain ⟨P,hP⟩ := shared_law k X
  have hv := variation hk hP
  have hp := threshold_law i
  let f := fun u ↦ allowance k u x y
  have hs : AEStronglyMeasurable f Scales.uniform := by
    have hm : Integrable f uniform := by
      apply finite_observable _ (table_meas k X)
      intro a b he
      apply allowance_eq
      intro j hj c hc w
      simpa [thresholdTable] using congrFun he (⟨j,hj⟩,⟨c,hc⟩,w)
    rw [← uniform_eq]
    exact hm.aestronglyMeasurable
  have hf : AEStronglyMeasurable f ((tapeLaw t).map (fun ω ↦ clamp (ω i))) := hp.map_eq.symm ▸ hs
  rw [← integral_map hp.aemeasurable hf,hp.map_eq,
    ← hP.2 f (fun _ _ _ _ he ↦ allowance_eq x y he)]
  let v := 818 * m k * K k * dist x y
  let w := 30008 * Scales.ell k ^ 2 * m k
  change P.mean (fun u ↦ v + w * T k u x y) ≤ _
  rw [Spatial.average_affine P (fun u ↦ T k u x y) v w]
  have hm := m_pos k
  have hK := K_pos k
  have hd : 0 ≤ dist x y := dist_nonneg
  have hw : 0 ≤ w := by unfold w; positivity
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x y) hw)).trans
  have hn := mul_nonneg (mul_nonneg hm.le hK.le) hd
  have he := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (Scales.ell_ge hk.positive)) hn
  unfold v w distanceLoss
  linarith

end OnlineMetricMatching.RunningTime
