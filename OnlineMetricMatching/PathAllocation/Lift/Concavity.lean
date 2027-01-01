module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Joint concavity of the two price rewards

`concaveOn_tailValue` includes the linear price times the tail probability.
`concaveOn_offerReward` treats the flow and normalized price together. The supporting
planes below only need to dominate points on the same face when the contact point
has zero mass. This handles closed intervals without differentiating at zero.
-/

@[expose] public section
noncomputable section

open Real Set

namespace OnlineMetricMatching.PathAllocation

/-- Normalized edge prices. -/
def priceRange : Set ℝ := Icc (-1) 1

/-- Price coefficient of the variance. -/
def psi (t : ℝ) := 2 + t - t ^ 2 / 4

/-- One upper tail, after factoring out the discount times the edge length. -/
def tailValue (β : ℝ) (z : ℝ × ℝ) :=
  z.2 * z.1 + 100 / β * binEntropy z.1 + β * psi z.2 * (z.1 * (1 - z.1))

/-- Entropic flow reward before the scale and index multiplier. -/
def flowEntropy (ω y : ℝ) := y * (log (2 * ω) + 2) - y * log y

/-- One offer on one edge, including the price. -/
def offerReward (δ ω : ℝ) (z : ℝ × ℝ) :=
  100 / δ * flowEntropy ω z.1 + (2 + z.2 - δ * z.2 ^ 2 / 2) * z.1

theorem flowEntropy_eq {ω : ℝ} (hω : 0 < ω) (y : ℝ) :
    flowEntropy ω y = y * log (2 * exp 2 * ω / y) := by
  by_cases hy : y = 0
  · simp [hy, flowEntropy]
  rw [log_div (by positivity) hy, mul_right_comm (2 : ℝ), log_mul (by positivity)
    (by positivity), log_exp]
  unfold flowEntropy
  ring

theorem continuous_tailValue (β : ℝ) : Continuous (tailValue β) := by
  unfold tailValue
  unfold psi
  fun_prop

theorem continuous_offerReward (δ ω : ℝ) : Continuous (offerReward δ ω) := by
  have h : Continuous (flowEntropy ω) :=
    (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  unfold offerReward
  fun_prop

private def gap (x p : ℝ) := x * log x - x * log p - x + p

-- A square-root lower bound on the gap from the entropy tangent.
private lemma sqrt_gap {x p : ℝ} (hx : 0 ≤ x) (hp' : 0 ≤ p) (hp : x = 0 ∨ 0 < p) :
    (√x - √p) ^ 2 ≤ gap x p := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, gap, sq_sqrt hp']
  have hp₀ := hp.resolve_left h.ne'
  have hl := log_le_sub_one_of_pos (show 0 < √p / √x by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hp', log_sqrt hx,
    le_sub_iff_add_le, le_div_iff₀ (by positivity)] at hl
  have hm := mul_le_mul_of_nonneg_right hl (sqrt_nonneg x)
  rw [mul_assoc, ← sq, sq_sqrt hx] at hm
  unfold gap
  nlinarith only [hm, sq_sqrt hx, sq_sqrt hp']

-- The entropy tangent pays for the mixed price term. A small part of the
-- quadratic price curvature is enough even when the two masses are far apart.
private lemma mixed {x p d c z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hs : x = 0 ∨ 0 < p)
    (hd : 0 < d) (hd' : d ≤ 1) (hc : |c| ≤ 3) (hz : |z| ≤ 2) :
    (x - p) * c * z ≤ 100 / d * gap x p + d / 8 * x * z ^ 2 := by
  have hg := sqrt_gap hx hp hs
  have hcz : |d * c * z| ≤ 6 := by
    rw [abs_mul, abs_mul, abs_of_pos hd]
    exact (mul_le_mul (mul_le_mul hd' hc (abs_nonneg _) zero_le_one)
      hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hcz).1 (sq_nonneg (√x - √p))
  have h₂ := mul_le_mul_of_nonneg_right
    (show c ^ 2 ≤ 9 by nlinarith [(abs_le.mp hc).1, (abs_le.mp hc).2])
    (sq_nonneg (√x - √p))
  have h₃ := sq_nonneg (d * z * √x - 8 * c * (√x - √p))
  have he : (x - p) * c * z * d =
      2 * (d * z * √x) * (c * (√x - √p)) - d * c * z * (√x - √p) ^ 2 := by
    linear_combination -d*c*z * (sq_sqrt hx) + d*c*z * (sq_sqrt hp)
  apply le_of_mul_le_mul_right _ hd
  rw [he, add_mul, mul_right_comm (100 / d), div_mul_cancel₀ _ hd.ne']
  have he₂ : (d * z * √x) ^ 2 = d ^ 2 * z ^ 2 * x := by
    rw [mul_pow, mul_pow, sq_sqrt hx]
  linarith only [h₁, h₂, h₃, he₂, hg, sq_nonneg (√x - √p)]

private lemma plane {u : ℝ} {f : ℝ × ℝ → ℝ}
    (support : ∀ p ∈ Icc 0 u, ∀ t ∈ priceRange, ∃ A B : ℝ,
      ∀ x ∈ Icc 0 u, ∀ s ∈ priceRange, (x = 0 ∨ 0 < p) → (x = u ∨ p < u) →
        f (x, s) ≤ f (p, t) + A * (x - p) + B * (s - t)) :
    ConcaveOn ℝ (Icc 0 u ×ˢ priceRange) f := by
  have cv : Convex ℝ (Icc 0 u ×ˢ priceRange) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨cv, ?_⟩
  rintro ⟨x,s⟩ ⟨hx,hs⟩ ⟨y,r⟩ ⟨hy,hr⟩ a b ha hb hab
  rcases ha.eq_or_lt with h | ha
  · simp [← h, show b = 1 by linarith]
  rcases hb.eq_or_lt with h | hb
  · simp [← h, show a = 1 by linarith]
  let p := a * x + b * y
  let t := a * s + b * r
  have hpt : (p,t) ∈ Icc 0 u ×ˢ priceRange :=
    cv (show (x,s) ∈ _ from ⟨hx,hs⟩) (show (y,r) ∈ _ from ⟨hy,hr⟩) ha.le hb.le hab
  obtain ⟨A,B,H⟩ := support p hpt.1 t hpt.2
  change x ∈ Icc 0 u at hx
  change y ∈ Icc 0 u at hy
  have hp : (x = 0 ∧ y = 0) ∨ 0 < p := by
    by_cases h : x = 0 ∧ y = 0
    · exact Or.inl h
    right
    unfold p
    rcases hx.1.eq_or_lt with e | e
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx.1)
        (mul_pos hb (lt_of_le_of_ne hy.1 fun f ↦ h ⟨e.symm, f.symm⟩))
    exact add_pos_of_pos_of_nonneg (mul_pos ha e) (mul_nonneg hb.le hy.1)
  have hu : (x = u ∧ y = u) ∨ p < u := by
    by_cases h : x = u ∧ y = u
    · exact Or.inl h
    right
    unfold p
    rcases hx.2.eq_or_lt with e | e
    · nlinarith only [congrArg (· * u) hab, mul_lt_mul_of_pos_left
        (lt_of_le_of_ne hy.2 fun f ↦ h ⟨e,f⟩) hb, congrArg (a * ·) e]
    nlinarith only [congrArg (· * u) hab, mul_lt_mul_of_pos_left e ha,
      mul_le_mul_of_nonneg_left hy.2 hb.le]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (H x hx s hs (hp.imp_left And.left)
      (hu.imp_left And.left)) ha.le)
    (mul_le_mul_of_nonneg_left (H y hy r hr (hp.imp_left And.right)
      (hu.imp_left And.right)) hb.le)
  change a * f (x,s) + b * f (y,r) ≤ f (p,t)
  apply h.trans
  linear_combination (f (p,t) - A*p - B*t) * hab

private lemma price_dist {s t : ℝ} (hs : s ∈ priceRange) (ht : t ∈ priceRange) :
    |s - t| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

theorem psi_nonneg {t : ℝ} (ht : t ∈ priceRange) : 0 ≤ psi t := by
  unfold psi
  nlinarith [ht.1, ht.2]

/-- Joint supporting plane on the face of the reference flow. -/
theorem offerReward_plane {δ ω p t x s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : p ∈ Icc 0 (2 * ω)) (ht : t ∈ priceRange)
    (hx : x ∈ Icc 0 (2 * ω)) (hs : s ∈ priceRange) (hxp : x = 0 ∨ 0 < p) :
    offerReward δ ω (x,s) ≤ offerReward δ ω (p,t) +
      (100 / δ * (log (2 * ω) + 1 - log p) + (2 + t - δ * t ^ 2 / 2)) * (x - p) +
      (1 - δ * t) * p * (s - t) := by
  have hc : |1 - δ * t| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hm := mixed hx.1 hp.1 hxp hδ hδ' hc (price_dist hs ht)
  unfold gap at hm
  simp only [offerReward, flowEntropy]
  linarith only [hm, mul_nonneg (mul_nonneg hδ.le hx.1) (sq_nonneg (s - t))]

/-- Both flow and price may vary, including at zero flow. -/
theorem concaveOn_offerReward {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (ω : ℝ) :
    ConcaveOn ℝ (Icc 0 (2 * ω) ×ˢ priceRange) (offerReward δ ω) := by
  apply plane
  intro p hp t ht
  refine ⟨100 / δ * (log (2 * ω) + 1 - log p) + (2 + t - δ * t ^ 2 / 2),
    (1 - δ * t) * p, ?_⟩
  exact fun _ hx _ hs hxp _ ↦ offerReward_plane hδ hδ' hp ht hx hs hxp

private lemma tail_mixed {x p β c z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (h₀ : x = 0 ∨ 0 < p) (h₁ : x = 1 ∨ p < 1)
    (hb : 0 < β) (hb' : β ≤ 1) (hc : |c| ≤ 3) (hz : |z| ≤ 2) :
    (x - p) * c * z ≤ 100 / β * (gap x p + gap (1 - x) (1 - p)) +
      β / 4 * (x * (1 - x)) * z ^ 2 := by
  have hx' := sub_nonneg.mpr hx.2
  have hp' := sub_nonneg.mpr hp.2
  have hs : 1 - x = 0 ∨ 0 < 1 - p := h₁.imp (fun e ↦ sub_eq_zero.mpr e.symm) sub_pos.mpr
  rcases le_total x (1/2) with h | h
  · have hg := (sq_nonneg _).trans (sqrt_gap hx' hp' hs)
    have he : x ≤ 2 * (x * (1 - x)) := by nlinarith [hx.1]
    linarith only [mixed hx.1 hp.1 h₀ hb hb' hc hz,
      mul_nonneg (show 0 ≤ 100 / β by positivity) hg,
      mul_le_mul_of_nonneg_right he (mul_nonneg hb.le (sq_nonneg z))]
  have hg := (sq_nonneg _).trans (sqrt_gap hx.1 hp.1 h₀)
  have he : 1 - x ≤ 2 * (x * (1 - x)) := by nlinarith [hx.2]
  have hc' : |-c| ≤ 3 := by rwa [abs_neg]
  linarith only [mixed hx' hp' hs hb hb' hc' hz,
    mul_nonneg (show 0 ≤ 100 / β by positivity) hg,
    mul_le_mul_of_nonneg_right he (mul_nonneg hb.le (sq_nonneg z))]

/-- Joint supporting plane on the face of the reference tail probability. -/
theorem tailValue_plane {β p t x s : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (hp : p ∈ Icc 0 1) (ht : t ∈ priceRange) (hx : x ∈ Icc 0 1)
    (hs : s ∈ priceRange) (h₀ : x = 0 ∨ 0 < p) (h₁ : x = 1 ∨ p < 1) :
    tailValue β (x,s) ≤ tailValue β (p,t) +
      (t + 100 / β * (log (1 - p) - log p) + β * psi t * (1 - 2 * p)) * (x - p) +
      (p + β * (1 - t / 2) * (p * (1 - p))) * (s - t) := by
  have hc : |1 + β * (1 - x - p) * (1 - t / 2)| ≤ 3 := by
    have hu : |1 - x - p| ≤ 1 := abs_le.mpr (by
      constructor <;> linarith [hx.1, hx.2, hp.1, hp.2])
    have hv : |1 - t / 2| ≤ 2 := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_mul, abs_mul, abs_of_pos hb]
    linarith only [mul_le_mul (mul_le_mul hb' hu (abs_nonneg _) zero_le_one)
      hv (abs_nonneg _) (by norm_num)]
  have hm := tail_mixed hx hp h₀ h₁ hb hb' hc (price_dist hs ht)
  have hn := mul_nonneg (mul_nonneg hb.le (psi_nonneg ht)) (sq_nonneg (x - p))
  simp only [tailValue, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_eq_neg, psi]
  unfold gap at hm
  unfold psi at hn
  linarith only [hm, hn]

/-- The entropy and the quadratic variance term absorb the mixed price curvature,
including that of the bilinear part. -/
theorem concaveOn_tailValue {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) :
    ConcaveOn ℝ (Icc 0 1 ×ˢ priceRange) (tailValue β) := by
  apply plane
  intro p hp t ht
  refine ⟨t + 100 / β * (log (1 - p) - log p) + β * psi t * (1 - 2 * p),
    p + β * (1 - t / 2) * (p * (1 - p)), ?_⟩
  exact fun _ hx _ hs ↦ tailValue_plane hb hb' hp ht hx hs

/-- The entropy component is strictly increasing up to the full offer capacity. -/
theorem strictMonoOn_flowEntropy (ω : ℝ) :
    StrictMonoOn (flowEntropy ω) (Icc 0 (2 * ω)) := by
  intro x hx y hy h
  have hpos := hx.1.trans_lt h
  have hg := (sq_nonneg _).trans (sqrt_gap hx.1 hy.1 (Or.inr hpos))
  have hl := log_le_log hpos hy.2
  unfold flowEntropy
  unfold gap at hg
  linarith only [hg, h, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hl)]

/-- More flow strictly improves the reward at every admissible price. -/
theorem strictMonoOn_offerReward {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : t ∈ priceRange) (ω : ℝ) :
    StrictMonoOn (fun y ↦ offerReward δ ω (y,t)) (Icc 0 (2 * ω)) := by
  intro x hx y hy h
  have hk : 0 ≤ 2 + t - δ * t ^ 2 / 2 := by
    nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_right hδ' (sq_nonneg t)]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (strictMonoOn_flowEntropy ω hx hy h) (by positivity))
    (mul_le_mul_of_nonneg_left h.le hk)

theorem offerReward_nonneg {δ ω y t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hy : y ∈ Icc 0 (2 * ω)) (ht : t ∈ priceRange) :
    0 ≤ offerReward δ ω (y,t) := by
  simpa [offerReward, flowEntropy] using (strictMonoOn_offerReward hδ hδ' ht ω).monotoneOn
    (show (0 : ℝ) ∈ Icc 0 (2 * ω) from ⟨le_rfl, hy.1.trans hy.2⟩) hy hy.1

/-- The part of the tail value beyond the bilinear price term is nonnegative. -/
theorem price_le_tailValue {β p t : ℝ} (hb : 0 < β) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ priceRange) : t * p ≤ tailValue β (p,t) := by
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (binEntropy_nonneg hp.1 hp.2)))
    (mul_nonneg (mul_nonneg hb.le (psi_nonneg ht)) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)))

/-- Exact reward change, with the secant coefficient in the route accounting interval. -/
theorem offerReward_increment {δ s t : ℝ} (hδ : 0 ≤ δ)
    (hs : s ∈ priceRange) (ht : t ∈ priceRange) (ω y : ℝ) :
    ∃ a ∈ Icc (1 - δ) (1 + δ),
      offerReward δ ω (y,s) - offerReward δ ω (y,t) = a * y * (s - t) := by
  refine ⟨1 - δ * (s + t) / 2, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hs.2, ht.2]
  · nlinarith [hs.1, ht.1]
  · simp only [offerReward]
    ring

/-- Secant bound for the adverse price term after subtracting the linear part. -/
theorem tailValue_increment {s t : ℝ} (hs : s ∈ priceRange) (ht : t ∈ priceRange)
    (β p : ℝ) : ∃ a ∈ Icc (1/2 : ℝ) (3/2),
      tailValue β (p,s) - tailValue β (p,t) =
        (p + β * a * (p * (1 - p))) * (s - t) := by
  refine ⟨1 - (s + t) / 4, ⟨?_, ?_⟩, ?_⟩
  · linarith [hs.2, ht.2]
  · linarith [hs.1, ht.1]
  · simp only [tailValue, psi]
    ring

end OnlineMetricMatching.PathAllocation
