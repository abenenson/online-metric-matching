module

public import OnlineMetricMatching.PathAllocation.Charge.ChargeModulusEntropy

/-!
# Joint bounds for the two price rewards

`tail` and `offer` retain linear dependence on the price displacement.
Only the probability or flow displacement requires a square root.
-/

@[expose] public section
noncomputable section

open Real Set

namespace OnlineMetricMatching.PathAllocation.ChargeModulus

variable {s t p q β B x y ω δ U D H E : ℝ}

private lemma scaled {a u A W : ℝ} (ha : |a| ≤ A) (hu : |u| ≤ W) :
    |a*u| ≤ A*W := by
  rw [abs_mul]
  exact mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma hundred {a b : ℝ} (ha : 0 < a) (hb : a⁻¹ ≤ b) : |100 / a| ≤ 100 * b := by
  rw [abs_of_pos (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Changing only the normalized price in the tail reward. -/
theorem tail_price (hb : 0 < β) (hb' : β ≤ 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ priceRange) (ht : t ∈ priceRange) :
    |tailValue β (p,s) - tailValue β (p,t)| ≤ 3 * |s-t| := by
  obtain ⟨a,ha,h⟩ := tailValue_increment hs ht β p
  rw [h]
  refine scaled ?_ le_rfl
  have ha' : 0 ≤ a := by linarith [ha.1]
  have hv : p * (1 - p) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp.1 (sub_nonneg.mpr hp.2), by linarith [hp.2,sq_nonneg p]⟩
  rw [abs_of_nonneg (add_nonneg hp.1 (mul_nonneg (by positivity) hv.1))]
  have h₁ := mul_le_of_le_one_left ha' hb'
  have h₂ := mul_le_of_le_one_right (mul_nonneg hb.le ha') hv.2
  linarith [hp.2, ha.2]

private lemma tail_mass (hb : 0 < β) (hb' : β ≤ 1) (hB : β⁻¹ ≤ B)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ priceRange) (he : |p-q| ≤ E) :
    |tailValue β (p,s) - tailValue β (q,s)| ≤ (4 + 400*B) * √E := by
  have hd := unit_displacement hp hq he
  have hl := scaled (show |s| ≤ 1 from abs_le.mpr hs) hd
  have hh := scaled (hundred hb hB) (binary hp hq he)
  have hψ : |β * psi s| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg hb.le (psi_nonneg hs))]
    apply (mul_le_of_le_one_left (psi_nonneg hs) hb').trans
    unfold psi
    linarith [hs.2,sq_nonneg s]
  have hv : |p*(1-p) - q*(1-q)| ≤ √E := by
    rw [show p*(1-p) - q*(1-q) = (1-p-q)*(p-q) by ring]
    have ha : |1-p-q| ≤ 1 := abs_le.mpr
      ⟨by linarith [hp.2,hq.2], by linarith [hp.1,hq.1]⟩
    simpa only [one_mul] using scaled ha hd
  have hk := scaled hψ hv
  simp only [tailValue]
  rw [abs_le] at hl hh hk ⊢
  constructor <;> linarith only [hl,hh,hk]

/-- Simultaneous tail and price perturbations. -/
theorem tail (hb : 0 < β) (hb' : β ≤ 1) (hB : β⁻¹ ≤ B)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ priceRange) (ht : t ∈ priceRange) (he : |p-q| ≤ E) :
    |tailValue β (p,s) - tailValue β (q,t)| ≤ (4 + 400*B) * √E + 3 * |s-t| :=
  (abs_sub_le _ (tailValue β (q,s)) _).trans
    (add_le_add (tail_mass hb hb' hB hp hq hs he) (tail_price hb hb' hq hs ht))

/-- Changing only the normalized price costs at most twice flow times displacement. -/
theorem offer_price (hd : 0 < δ) (hd' : δ ≤ 1) (hx : 0 ≤ x)
    (hs : s ∈ priceRange) (ht : t ∈ priceRange) (ω : ℝ) :
    |offerReward δ ω (x,s) - offerReward δ ω (x,t)| ≤ 2 * x * |s-t| := by
  obtain ⟨a,ha,h⟩ := offerReward_increment hd.le hs ht ω x
  rw [h]
  have hu : |a| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  exact scaled (scaled hu (abs_of_nonneg hx).le) le_rfl

/-- No log coefficient bound is needed for a padded zero-weight offer. -/
theorem offer_zero (δ s t : ℝ) (hx : x ∈ Icc (0 : ℝ) (2 * 0))
    (hy : y ∈ Icc (0 : ℝ) (2 * 0)) :
    |offerReward δ 0 (x,s) - offerReward δ 0 (y,t)| = 0 := by
  simp only [mul_zero, Icc_self, mem_singleton_iff] at hx hy
  simp [hx, hy, offerReward, flowEntropy]

/-- Coefficient given a flow bound U, a bound D on reciprocal curvature
parameter and a bound H on the absolute log of twice the weight. -/
def flowFactor (U D H : ℝ) := 100 * D * ((H+2)*U + 2*U^2) + 3*U

private lemma offer_mass (hd : 0 < δ) (hd' : δ ≤ 1) (hD : δ⁻¹ ≤ D)
    (hu : 1 ≤ U) (hH : |log (2*ω)| ≤ H)
    (hx : x ∈ Icc (0 : ℝ) U) (hy : y ∈ Icc (0 : ℝ) U)
    (hs : s ∈ priceRange) (he : |x-y| ≤ E) :
    |offerReward δ ω (x,s) - offerReward δ ω (y,s)| ≤ flowFactor U D H * √E := by
  have hxy := displacement hu hx hy he
  have hc : |log (2*ω) + 2| ≤ H+2 :=
    (abs_add_le ..).trans (add_le_add hH (abs_of_pos (by norm_num)).le)
  have hf : |flowEntropy ω x - flowEntropy ω y| ≤ ((H+2)*U + 2*U^2) * √E := by
    have hl := scaled hc hxy
    have hh := mul_log hu hx hy he
    unfold flowEntropy
    rw [abs_le] at hl hh ⊢
    constructor <;> linarith only [hl,hh]
  have ht : |2+s-δ*s^2/2| ≤ 3 := by
    have hu' := mul_le_of_le_one_left (sq_nonneg s) hd'
    rw [abs_le]
    constructor
    · nlinarith [hs.1,hs.2]
    linarith [hs.2, show 0 ≤ δ*s^2 by positivity]
  have h₁ := scaled (hundred hd hD) hf
  have h₂ := scaled ht hxy
  simp only [offerReward, flowFactor]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

/-- Simultaneous flow and price perturbations. For positive weight use the
bound on the log coefficient. At zero weight one can use `offer_zero` directly. -/
theorem offer (hd : 0 < δ) (hd' : δ ≤ 1) (hD : δ⁻¹ ≤ D)
    (hu : 1 ≤ U) (hcap : 2*ω ≤ U) (hH : |log (2*ω)| ≤ H)
    (hx : x ∈ Icc (0 : ℝ) (2*ω)) (hy : y ∈ Icc (0 : ℝ) (2*ω))
    (hs : s ∈ priceRange) (ht : t ∈ priceRange) (he : |x-y| ≤ E) :
    |offerReward δ ω (x,s) - offerReward δ ω (y,t)| ≤
      flowFactor U D H * √E + 2 * U * |s-t| := by
  apply (abs_sub_le _ (offerReward δ ω (y,s)) _).trans
  have hy' : y ≤ U := hy.2.trans hcap
  refine add_le_add (offer_mass hd hd' hD hu hH ⟨hx.1,hx.2.trans hcap⟩ ⟨hy.1,hy'⟩ hs he)
    ((offer_price hd hd' hy.1 hs ht ω).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end OnlineMetricMatching.PathAllocation.ChargeModulus
