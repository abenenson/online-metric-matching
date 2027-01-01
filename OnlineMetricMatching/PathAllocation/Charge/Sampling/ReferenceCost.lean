module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.ReferenceCostTree

/-!
# Expected marked row charge

`charge_bound` proves the fixed-destination estimate for `Row.charge`.
The two probabilistic inputs are the expected weighted ball counts and
the expected budget at each distance bin. Both refer to the same finite
uniform tape, with no independence requirement between them.
-/

@[expose] public section
noncomputable section

open Real Finset
open scoped BigOperators Classical

namespace OnlineMetricMatching.PathAllocation.ReferenceCost

open RowCharge

variable {Y S I V A K Ω : Type*} [Fintype Y] [Fintype I] [Fintype V]
    [Fintype A] [Fintype K] [Fintype Ω]

/-- Names of the cells hit by a closed ball. The distance function has
the request site fixed as its first argument. -/
def names (d : Y → ℝ) (cell : Y → V) (r : ℝ) :=
  (univ.filter (fun z ↦ d z ≤ r)).image cell

omit [Fintype V] in
theorem mem_names (d : Y → ℝ) (cell : Y → V) {r : ℝ} {z : Y} (h : d z ≤ r) :
    cell z ∈ names d cell r :=
  mem_image_of_mem cell (mem_filter.mpr ⟨mem_univ _,h⟩)

section Embedding

omit [Fintype V]

variable {U : Type*}

/-- Embed names from one level into a common ambient type. -/
theorem names_map (e : U ↪ V) (d : Y → ℝ) (cell : Y → U) (r : ℝ) :
    names d (fun z ↦ e (cell z)) r = (names d cell r).map e := by
  ext v
  simp only [names, mem_map, mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, ⟨z,hz,rfl⟩, rfl⟩
  rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨z,hz,rfl⟩

/-- Padding does not affect the weighted ball estimate. -/
theorem score_map (e : U ↪ V) (d : Y → ℝ) (cell : Y → U) (r : ℝ) :
    score (names d (fun z ↦ e (cell z)) r) = score (names d cell r) := by
  rw [names_map]
  simp only [score, card_map]

/-- The geometric mixture assigns the same mass to each embedded name. -/
theorem reference_map (e : U ↪ V) (s : ℕ → Finset U) (n : ℕ) (v : U) :
    referenceLaw (fun j ↦ (s j).map e) n (e v) = referenceLaw s n v := by
  have hu (j : ℕ) : uniform ((s j).map e) (e v) = uniform (s j) v := by
    simp only [uniform, mem_map', card_map]
  have hg (j : ℕ) : geometric (fun i ↦ (s i).map e) j n (e v) = geometric s j n v := by
    induction n generalizing j with
    | zero => exact hu j
    | succ n ih => simp only [geometric, hu, ih]
  simp only [referenceLaw, hu, hg]

end Embedding

/-- Quantity on the left of the weighted ball estimate (B). -/
def ballCost (depth : I → ℕ) (d : Y → ℝ) (cell : I → Y → V) (r : ℝ) :=
  ∑ k, (4:ℝ)^depth k * score (names d (cell k) r)

omit [Fintype V] in
/-- For integral distances a bound at natural radii suffices, including zero. -/
theorem real_radii (depth : I → ℕ) (d : Y → ℝ) (cell : Ω → I → Y → V)
    (hd : ∀ y, ∃ m : ℕ, d y = m) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m : ℕ, (𝔼 t, ballCost depth d (cell t) m) ≤ B * m)
    (r : ℝ) (hr : 0 ≤ r) :
    (𝔼 t, ballCost depth d (cell t) r) ≤ B * r := by
  have he : univ.filter (fun z ↦ d z ≤ r) =
      univ.filter (fun z ↦ d z ≤ (⌊r⌋₊ : ℝ)) := by
    ext z
    obtain ⟨m,hm⟩ := hd z
    simp [hm, Nat.le_floor_iff hr]
  apply le_trans _ ((h ⌊r⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hr) hb))
  simp only [ballCost, names, he, le_refl]

private lemma crossing_sum (x y : V) : ∑ v, crossing x y v = cut x y := by
  by_cases h : y = x
  · subst y
    have hz (v : V) : crossing x x v = 0 := by
      by_cases hv : v = x
      · simp [crossing,hv]
      simp [crossing,hv,Ne.symm hv]
    simp [hz, cut]
  have he (v : V) : crossing x y v =
      (if v = x then (1:ℝ) else 0) + (if y = v then 1 else 0) := by
    by_cases hv : v = x <;> simp [crossing,hv,h]
  simp [he, sum_add_distrib, cut, h]
  norm_num

omit [Fintype Y] in
/-- Count both separating edges in the tree distance. -/
theorem distance_eq (b : Row Y S I V A K) (y : Y) :
    b.P.d b.P.x y = ∑ k, (b.lev k).r * cut ((b.lev k).cell b.P.x) ((b.lev k).cell y) := by
  rw [← b.distance, Fintype.sum_prod_type]
  simp only [b.length, ← mul_sum, crossing_sum]

/-- Estimate (4). All radii, the mark, the dyadic scale of each bin and
the realized bin are fixed before the tape is drawn. The exponent p allows
any further enlargement of the log-log factor from 12. -/
theorem charge_bound (b : Ω → Row Y S I V A K) (x y : Y) (d : Y → ℝ)
    (depth : I → ℕ) (idx : A → ℕ) (hi : Function.Injective idx)
    (bin : Option A) (n : ℕ) {R κ L C D : ℝ} (p : ℕ) (hp : 12 ≤ p)
    (hr : 0 < R) (hk : 0 ≤ κ) (hl : 1 ≤ L) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hx : d x = 0) (hy : 0 ≤ d y) (covering : ∀ z, d z ≤ R * 2^n)
    (request : ∀ t, (b t).P.x = x) (mark : ∀ t, (b t).mark = R)
    (scale : ∀ t k, ((b t).lev k).r = 4 ^ depth k)
    (lower : ∀ t a, (b t).lower a = 2 ^ idx a) (realized : ∀ t, (b t).bins y = bin)
    (hbin : ∀ a, bin = some a → 2 ^ idx a ≤ d y)
    (reference : ∀ t k, ((b t).lev k).ref =
      referenceLaw (fun j ↦ names d ((b t).lev k).cell (R * 2^j)) n)
    (balls : ∀ r : ℝ, 0 ≤ r →
      (𝔼 t, ballCost depth d (fun k ↦ ((b t).lev k).cell) r) ≤ C * κ * r)
    (budgets : ∀ a, (𝔼 t, (b t).F a) ≤ D * κ * L^2 * 2 ^ idx a) :
    (𝔼 t, (b t).charge L y) ≤ (20 * C + 65 * D) * κ * L^p * target R (d y) := by
  let s := fun t k j ↦ names d ((b t).lev k).cell (R * 2^j)
  have ht := tree_bound (fun k ↦ (4:ℝ)^depth k) (fun _ ↦ by positivity) s
    (fun t k ↦ ((b t).lev k).cell x) (fun t k ↦ ((b t).lev k).cell y)
    (mul_nonneg hc hk) hr hy n (covering y)
    (fun t k j ↦ mem_names _ _ (by rw [hx]; positivity))
    (fun t k j h ↦ mem_names _ _ h)
    (fun j ↦ balls _ (by positivity))
  have hf := bins_bound idx hi (fun t ↦ (b t).F) hr hy
    (show 0 ≤ D * κ * L^2 by positivity) budgets bin hbin
  have he (t : Ω) : (b t).charge L y = L^10 *
      ((∑ k, (4:ℝ)^depth k * (cut (((b t).lev k).cell x) (((b t).lev k).cell y) +
        2 * loss (referenceLaw (s t k) n (((b t).lev k).cell y)))) +
      ((∑ a, xi (2 ^ idx a) R * (b t).F a) +
        binLoss (b t).F (fun a ↦ xi (2 ^ idx a) R) bin)) := by
    have heξ : (b t).ξ = fun a ↦ xi (2 ^ idx a) R := by
      funext a
      rw [Row.ξ, lower, mark]
    rw [Row.charge, distance_eq, Row.pathLoss, realized, heξ]
    simp only [request, scale, reference, s, mul_add, sum_add_distrib,
      mul_left_comm _ (2:ℝ), ← mul_sum]
    ring
  simp only [he]
  rw [← mul_expect, expect_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add ht hf) (by positivity : 0 ≤ L^10)).trans ?_
  have hn := hr.le.trans (mark_le_target hy)
  have h₁ := pow_le_pow_right₀ hl (show 10 ≤ p by omega)
  have h₂ := pow_le_pow_right₀ hl hp
  rw [show (12:ℕ) = 10+2 by decide, pow_add] at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg hc hk) hn),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hd hk) hn)]

end OnlineMetricMatching.PathAllocation.ReferenceCost
