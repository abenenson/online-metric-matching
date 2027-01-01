module

public import OnlineMetricMatching.PathAllocation.Lift.Concavity
public import Mathlib.Topology.Order.Compact

/-!
# Assembling and maximizing rewards

Use one ambient space for data, normalized prices, flows and extension variables.
An affine observation gives a pair of scalar inputs, for instance a route sum and
a price difference. Projecting the feasible set retains the coordinates of interest.
-/

@[expose] public section
noncomputable section

open Set

namespace OnlineMetricMatching.PathAllocation

variable {E P : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]

/-- A compact convex box cut out further by affine inequalities. Use both signs
of a constraint for an equality. The index type can include all edges and prefixes. -/
theorem compact_convex_constraints {ι : Type*} {box : Set E} (hk : IsCompact box)
    (hc : Convex ℝ box) (lhs : ι → E →ᵃ[ℝ] ℝ) (rhs : ι → ℝ)
    (hl : ∀ i, Continuous (lhs i)) :
    IsCompact (box ∩ ⋂ i, lhs i ⁻¹' Iic (rhs i)) ∧
      Convex ℝ (box ∩ ⋂ i, lhs i ⁻¹' Iic (rhs i)) :=
  ⟨hk.inter_right (isClosed_iInter fun i ↦ isClosed_Iic.preimage (hl i)),
   hc.inter (convex_iInter fun i ↦ (convex_Iic _).affine_preimage (lhs i))⟩

/-- A finite weighted sum of continuous concave rewards on affine observations.
The individual domains need only contain the observed points. -/
theorem aggregate_rewards {ι : Type*} [Fintype ι] {s : Set E} (hs : Convex ℝ s)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : ι → E →ᵃ[ℝ] P) (hg : ∀ i, Continuous (g i))
    {D : ι → Set P} (hd : ∀ i, MapsTo (g i) s (D i))
    {f : ι → P → ℝ} (hf : ∀ i, Continuous (f i)) (hc : ∀ i, ConcaveOn ℝ (D i) (f i)) :
    Continuous (fun x ↦ ∑ i, w i * f i (g i x)) ∧
      ConcaveOn ℝ s (fun x ↦ ∑ i, w i * f i (g i x)) := by
  refine ⟨continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((hf i).comp (hg i)),
    hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := ((hc i).comp_affineMap (g i)).2 (show x ∈ g i ⁻¹' D i from hd i hx)
    (show y ∈ g i ⁻¹' D i from hd i hy) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (hw i)]

variable {s : Set E} {π : E →ᵃ[ℝ] P} {f : E → ℝ}

/-- Optimize over the hidden coordinates. Used only on the projected feasible set. -/
def partialValue (s : Set E) (π : E →ᵃ[ℝ] P) (f : E → ℝ) (p : P) : ℝ :=
  sSup (f '' (s ∩ π ⁻¹' {p}))

variable [T1Space P]

/-- Every projected point has a maximizing lift, even at a degenerate face. -/
theorem partialValue_attained (hk : IsCompact s) (hπ : Continuous π)
    (hf : ContinuousOn f s) {p : P} (hp : p ∈ π '' s) :
    ∃ x ∈ s, π x = p ∧ partialValue s π f p = f x ∧
      ∀ y ∈ s, π y = p → f y ≤ f x := by
  obtain ⟨z,hz,hzp⟩ := hp
  have hne : (s ∩ π ⁻¹' {p}).Nonempty := ⟨z,hz,hzp⟩
  obtain ⟨x,hx,hm⟩ := (hk.inter_right (isClosed_singleton.preimage hπ)).exists_isMaxOn
    hne (hf.mono inter_subset_left)
  exact ⟨x,hx.1,hx.2,(hm.isLUB hx).csSup_eq (hne.image f),
    fun y hy hyp ↦ isMaxOn_iff.mp hm y ⟨hy,hyp⟩⟩

/-- Partial maximization preserves joint concavity in every retained coordinate. -/
theorem concaveOn_partialValue (hk : IsCompact s) (hπ : Continuous π)
    (hf : ContinuousOn f s) (hc : ConcaveOn ℝ s f) :
    ConcaveOn ℝ (π '' s) (partialValue s π f) := by
  have cv := hc.1.affine_image π
  refine ⟨cv, ?_⟩
  intro p hp q hq a b ha hb hab
  obtain ⟨x,hx,hxp,ex,_⟩ := partialValue_attained hk hπ hf hp
  obtain ⟨y,hy,hyq,ey,_⟩ := partialValue_attained hk hπ hf hq
  obtain ⟨z,_,_,ez,hm⟩ := partialValue_attained hk hπ hf (cv hp hq ha hb hab)
  rw [ex,ey,ez]
  apply (hc.2 hx hy ha hb hab).trans
  apply hm _ (hc.1 hx hy ha hb hab)
  rw [Convex.combo_affine_apply hab, hxp, hyq]

/-- Specialization to routes. Each index is an offer-edge pair, including any
extension steps. Its two affine observations are flow and normalized price.
The projection can retain the entire prefix and all prices. -/
theorem routeValue_concave {ι : Type*} [Fintype ι]
    (hk : IsCompact s) (hs : Convex ℝ s) (hπ : Continuous π)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) {w ω : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ι → E →ᵃ[ℝ] (ℝ × ℝ)) (hg : ∀ i, Continuous (g i))
    (hr : ∀ i, MapsTo (g i) s (Icc 0 (2 * ω i) ×ˢ priceRange)) :
    ConcaveOn ℝ (π '' s) (partialValue s π fun x ↦ ∑ i, w i * offerReward δ (ω i) (g i x)) := by
  obtain ⟨hf,hc⟩ := aggregate_rewards hs hw g hg hr
    (fun i ↦ continuous_offerReward δ (ω i)) (fun i ↦ concaveOn_offerReward hd hd' (ω i))
  exact concaveOn_partialValue hk hπ hf.continuousOn hc

end OnlineMetricMatching.PathAllocation
