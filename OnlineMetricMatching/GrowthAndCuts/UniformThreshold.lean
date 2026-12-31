module

public import OnlineMetricMatching.GrowthAndCuts.DyadicClasses
public import OnlineMetricMatching.Redirection.FiniteLotteries
public import OnlineMetricMatching.GrowthAndCuts.ThresholdChanges

/-!
# A single uniform threshold for the whole geometry

Compress the joint table of all tests of one uniform scalar to a finite lottery.
Every observable of that table keeps its expectation. A change at one threshold
therefore has the same small probability as for the continuous uniform law.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]
variable {k b i j r c l : ℕ} {x y : X} {u : ℝ} {σ : Offset k}


open MeasureTheory
open Scales (uniform chance changed)

lemma uniform_threshold : Scales.BoundedCoin uniform clamp 1 := by
  constructor
  · unfold clamp
    fun_prop
  intro l u hlu
  have he : ∀ᵐ t ∂uniform, clamp t = t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Tree.Plan.clamp_eq (Set.Ioc_subset_Icc_self ht)
  unfold chance
  rw [integral_congr_ae (g := (Set.Icc l u).indicator (1 : ℝ → ℝ)) ?_,
    integral_indicator_one measurableSet_Icc,one_mul]
  · have hle : uniform.real (Set.Icc l u) ≤ volume.real (Set.Icc l u) :=
      ENNReal.toReal_mono (by simp) (Measure.restrict_le_self _)
    simpa [Measure.real, volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)] using hle
  filter_upwards [he] with z hz
  simp [hz,ind,Set.indicator]

lemma pass_test (j b : ℕ) (u : ℝ) (x : X) :
    pass u j b x ↔ near x (high j b) (0 + (R j / 256) * clamp u) := by
  rw [pass,show (0:ℝ) + R j / 256 * clamp u = R j * clamp u / 256 by ring]

lemma pass_meas (j b : ℕ) (x : X) : MeasurableSet {u | pass u j b x} :=
  Scales.near_meas (F := fun u ↦ pass u j b) uniform_threshold.meas (pass_test j b) x

def SharedLaw (k : ℕ) (X : Type) [MetricSpace X] [Fintype X] (P : Lottery ℝ) :=
  (∀ i, P.draw i ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ f : ℝ → ℝ, (∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    (∀ j ∈ levels k, ∀ b ∈ classes k, ∀ x : X, pass u j b x ↔ pass v j b x) →
      f u = f v) → P.mean f = ∫ u, f u ∂uniform

theorem shared_law (k : ℕ) (X : Type) [MetricSpace X] [Fintype X] :
    ∃ P : Lottery ℝ, SharedLaw k X P := by
  let Q := fun (i : ↥(levels k) × ↥(classes k) × X) (u : ℝ) ↦ pass u i.1 i.2.1 i.2.2
  have h : ∀ᵐ t ∂uniform, t ∈ Set.Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht
  obtain ⟨p,hp⟩ := Redirection.compress uniform Q (fun _ ↦ pass_meas ..) _ h
  refine ⟨p.map Subtype.val,fun i ↦ (p.draw i).property,fun f hf ↦ hp f ?_⟩
  intro u v hu hv he
  exact hf u v hu hv fun j hj b hb x ↦ he (⟨j,hj⟩,⟨b,hb⟩,x)

def toggled (j b : ℕ) (x y : X) := changed (fun u ↦ pass u j b) x y

lemma toggle_bound {P : Lottery ℝ} (hp : SharedLaw k X P)
    (hj : j ∈ levels k) (hb : b ∈ classes k) (x y : X) :
    R j * P.mean (fun u ↦ ind (toggled j b x y u)) ≤ 256 * dist x y := by
  rw [hp.2 _ (by
    intro u v _ _ he
    simp only [toggled,changed]
    rw [he j hj b hb x,he j hj b hb y])]
  have hr : 0 < R j / 256 := by have := R_pos j; positivity
  have hh := Scales.threshold (F := fun u ↦ pass u j b) uniform_threshold
    zero_le_one hr (pass_test j b) x y
  apply (mul_le_mul_of_nonneg_left hh (R_pos j).le).trans
  have := R_pos j
  field_simp
  linarith

end OnlineMetricMatching.SegmentGuides
