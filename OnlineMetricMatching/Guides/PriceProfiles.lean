module

public import OnlineMetricMatching.Guides.Resampling

/-!
# One-coordinate price profiles

Fix the other coins and a site. Each color competes against the minimum of the other
prices and the cap. The resulting function has one hinge. Its Lipschitz and derivative
bounds provide the regularity needed for one-dimensional integration.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides.Axis
open MeasureTheory Filter Set
open scoped NNReal Topology

structure Profile where
  offset : ℝ
  linear : ℝ
  bend : ℝ
  knot : ℝ

namespace Profile

def clip (z : ℝ) := max 0 (min 1 z)

def val (p : Profile) (z : ℝ) :=
  p.offset + p.linear * clip z + p.bend * max 0 (clip z - p.knot)

def slope (p : Profile) (z : ℝ) :=
  p.linear + if p.knot < z then p.bend else 0

private theorem positive_part (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs _ _ _

theorem lip (p : Profile) {L₀ : ℝ≥0} (h : |p.linear| + |p.bend| ≤ L₀) :
    LipschitzWith L₀ p.val := by
  have hc : LipschitzWith 1 clip := (LipschitzWith.id.const_min _).const_max _
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have he := hc.dist_le_mul u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at he
  rw [Real.dist_eq, val, val, add_sub_add_comm, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h dist_nonneg)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((positive_part _ _).trans
      (by rw [sub_sub_sub_cancel_right]; exact he)) (abs_nonneg _))

theorem deriv (p : Profile) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hk : z ≠ p.knot) :
    HasDerivAt p.val (p.slope z) z := by
  have hc : clip =ᶠ[𝓝 z] id := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
    simp [clip, min_eq_right hu.2.le, max_eq_right hu.1.le]
  have hid := (hasDerivAt_id z).congr_of_eventuallyEq hc
  have h₀ := (hid.const_mul p.linear).const_add p.offset
  have ht : HasDerivAt (fun u ↦ max 0 (clip u - p.knot))
      (if p.knot < z then (1 : ℝ) else 0) z := by
    split
    · rename_i h
      apply (hid.sub_const p.knot).congr_of_eventuallyEq
      filter_upwards [hc, lt_mem_nhds h] with u hu hv
      exact max_eq_right (sub_nonneg.mpr (by rw [hu]; exact le_of_lt hv))
    · rename_i h
      apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hc, gt_mem_nhds (lt_of_le_of_ne (not_lt.mp h) hk)] with u hu hv
      exact max_eq_left (sub_nonpos.mpr (by rw [hu]; exact le_of_lt hv))
  apply (h₀.add (ht.const_mul p.bend)).congr_deriv
  unfold slope
  split <;> simp

end Profile

variable {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {μ : Measure Ω}
  {θ : Ω → X → ℝ} {a : Axis Ω X}

/-- One price profile per line and site. Values at the two endpoints
are fixed. Slopes may take either convention at a knot. -/
structure Lines (a : Axis Ω X) (θ : Ω → X → ℝ) where
  profile : Ω → X → Profile
  value : ∀ ω y z, θ (a.line ω z) y = (profile ω y).val z
  slope : ∀ ω y z, z ∈ Ioo (0 : ℝ) 1 → z ≠ (profile ω y).knot →
    a.slope (a.line ω z) y = (profile ω y).slope z

omit [MeasurableSpace Ω] in
theorem Lines.regular (d : a.Lines θ) (ω : Ω) :
    ∃ L₀ : ℝ≥0, ∀ y, LipschitzWith L₀ (fun z ↦ θ (a.line ω z) y) := by
  obtain ⟨M, hm⟩ := (Set.finite_range
    (fun y ↦ |(d.profile ω y).linear| + |(d.profile ω y).bend|)).bddAbove
  refine ⟨M.toNNReal, fun y ↦ ?_⟩
  rw [funext (d.value ω y)]
  exact (d.profile ω y).lip ((hm (mem_range_self y)).trans (Real.le_coe_toNNReal _))

omit [MeasurableSpace Ω] in
theorem Lines.derivatives (d : a.Lines θ) (ω : Ω) :
    ∀ᵐ z : ℝ, z ∈ Icc (0 : ℝ) 1 →
      ∀ y, HasDerivAt (fun u ↦ θ (a.line ω u) y) (a.slope (a.line ω z) y) z := by
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1,
    ae_all_iff.mpr (fun y ↦ volume.ae_ne (d.profile ω y).knot)] with z h₀ h₁ h hz y
  have hi : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hz.1 h₀.symm, lt_of_le_of_ne hz.2 h₁⟩
  rw [d.slope ω y z hi (h y), funext (d.value ω y)]
  exact (d.profile ω y).deriv hi (h y)

theorem Independent.valid [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : a.Independent μ ν) (d : a.Lines θ)
    (hac : AbsolutelyContinuousOnInterval a.density 0 1)
    (hn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ a.density z)
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, |deriv a.density z| ≤ a.rate * a.density z)
    (hl : ∀ x ω, a.lower x ω ∈ Icc (0 : ℝ) 1)
    (hc : ∀ x, a.coeff x ∈ Icc 0 a.cap) (hp : 0 ≤ a.cap) : a.Valid μ θ :=
  ⟨hac, hn, hd, hl, hc, hp, h.resample hl, d.regular, d.derivatives⟩

end OnlineMetricMatching.Guides.Axis
