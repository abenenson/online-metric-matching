module

public import OnlineMetricMatching.RunningTime.UniformCoins.FreshBlock

/-!
# A uniform residue from one real comparison scan

Take the first right endpoint above the draw, including equality.
The half-open cells all have the same volume, and the zero endpoint
is assigned to the first cell. No integer rounding operation is required.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open Set

def eligible (k : ℕ) (t : ℝ) :=
  Finset.univ.filter fun i : Offset k ↦ t * m k ≤ (i.val : ℝ) + 1

def offset (k : ℕ) (t : ℝ) : Offset k :=
  if h : (eligible k t).Nonempty then (eligible k t).min' h else ⟨0,period_pos k⟩

def cell (k : ℕ) (i : Offset k) :=
  Set.Ioc ((i.val : ℝ) / m k) (((i.val : ℝ) + 1) / m k)

lemma cell_sub (k : ℕ) (i : Offset k) : cell k i ⊆ Set.Ioc (0:ℝ) 1 := by
  have hm := m_pos k
  apply Set.Ioc_subset_Ioc (by positivity)
  rw [div_le_iff₀ hm,one_mul,m]
  exact_mod_cast i.isLt

lemma offset_iff (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (i : Offset k) :
    offset k t = i ↔ t ∈ cell k i := by
  have hm := m_pos k
  have hp := period_pos k
  have he : (eligible k t).Nonempty := by
    refine ⟨⟨period k - 1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply (mul_le_of_le_one_left hm.le ht.2).trans
    dsimp only [m]
    exact_mod_cast (show period k ≤ period k - 1 + 1 by omega)
  let a := (eligible k t).min' he
  have ha : t * m k ≤ (a.val : ℝ) + 1 :=
    (Finset.mem_filter.mp (Finset.min'_mem _ he)).2
  have hb : (a.val : ℝ) < t * m k := by
    by_contra! hn
    have hpos : 0 < a.val := by
      exact_mod_cast (mul_pos ht.1 hm).trans_le hn
    let b : Offset k := ⟨a.val-1,by omega⟩
    have hba : a ≤ b := by
      apply Finset.min'_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.trans ?_⟩
      exact_mod_cast (show a.val ≤ b.val + 1 by unfold b; dsimp; omega)
    have : a.val ≤ a.val-1 := hba
    omega
  rw [offset,dite_eq_left he,cell,Set.mem_Ioc,div_lt_iff₀ hm,le_div_iff₀ hm]
  change a = i ↔ _
  constructor
  · rintro rfl
    exact ⟨hb,ha⟩
  rintro ⟨h₁,h₂⟩
  have hia : i.val < a.val + 1 := by exact_mod_cast h₁.trans_le ha
  have hai : a.val < i.val + 1 := by exact_mod_cast hb.trans_le h₂
  exact Fin.ext (by omega)

lemma cell_mass (k : ℕ) (i : Offset k) : uniform.real (cell k i) = (m k)⁻¹ := by
  have hm := m_pos k
  rw [uniform_eq,Scales.uniform,Measure.real,Measure.restrict_apply (show MeasurableSet (cell k i) from measurableSet_Ioc),
    Set.inter_eq_self_of_subset_left (cell_sub k i),cell,Real.volume_Ioc]
  rw [← sub_div,add_sub_cancel_left,one_div,ENNReal.toReal_ofReal (by positivity)]

lemma offset_integrable (k : ℕ) (i : Offset k) (x : ℝ) :
    Integrable ((cell k i).indicator (fun _ ↦ x)) uniform :=
  (integrable_const _).indicator measurableSet_Ioc

theorem offset_mean {T : ℕ} (j : Fin T) (k : ℕ) (f : Offset k → ℝ) :
    (∫ ω, f (offset k (clamp (ω j))) ∂tapeLaw T) = offsetMean k f := by
  let g := fun t ↦ ∑ i, (cell k i).indicator (fun _ ↦ f i) t
  have hm : Measurable g := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  have hp := threshold_law j
  have he : ∀ᵐ ω ∂tapeLaw T, f (offset k (clamp (ω j))) = g (clamp (ω j)) := by
    filter_upwards [hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)] with ω hω
    simp only [g,Set.indicator,← offset_iff k hω,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [integral_congr_ae he,← integral_map hp.aemeasurable hm.aestronglyMeasurable,
    hp.map_eq,← uniform_eq]
  unfold g
  rw [integral_finsetSum _ (fun i _ ↦ offset_integrable k i (f i))]
  have hc (i : Offset k) : MeasurableSet (cell k i) := measurableSet_Ioc
  simp only [integral_indicator_const _ (hc _),smul_eq_mul,cell_mass,← Finset.mul_sum,
    offsetMean,div_eq_mul_inv]
  exact mul_comm ..

end OnlineMetricMatching.RunningTime
