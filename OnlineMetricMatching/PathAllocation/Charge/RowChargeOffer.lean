module

public import OnlineMetricMatching.PathAllocation.Lift.Allocation

/-!
# A charge for a routed offer

`offer_bound` prices the edges directly against code weights. The tangent at
twice the offer weight times the event and code probabilities works even when
the allocation uses only part of its capacity or only some routes extend.
`delete_row` retains earlier routes, including their extensions.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace OnlineMetricMatching.PathAllocation.RowCharge

/-- Logarithmic loss, used at positive reference weights. -/
def loss (q : ℝ) := -log q

theorem loss_nonneg {q : ℝ} (h : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ loss q :=
  neg_nonneg.mpr (log_nonpos h.1 h.2)

/-- Supporting line for entropy, also at zero mass. -/
theorem tangent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    negMulLog p ≤ p * loss q + q - p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, hq.le]
  have hl := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hq h)) hp
  rw [log_div hq.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hl
  unfold negMulLog loss
  linarith

private theorem edge_bound {δ ω p y t b : ℝ} (hd : 0 < δ) (hw : 0 < ω)
    (hp : 0 < p) (hy : 0 ≤ y) (ht : t ∈ priceRange) (hb : 0 < b) :
    offerReward δ ω (y,t) ≤ (100 / δ * (1 + loss p) + 3) * y +
      100 / δ * (loss b * y) + (100 / δ * (2 * ω * p)) * b := by
  have h := tangent hy (show 0 < 2 * ω * p * b by positivity)
  unfold loss at h
  rw [log_mul (by positivity) hb.ne', log_mul (by positivity) hp.ne'] at h
  have ht' : 2 + t - δ * t ^ 2 / 2 ≤ 3 := by
    linarith [ht.2, show 0 ≤ δ * t ^ 2 by positivity]
  unfold negMulLog at h
  simp only [offerReward, flowEntropy, loss]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 100 / δ by positivity),
    mul_le_mul_of_nonneg_right ht' hy]

variable {T D I : Type*} [Fintype T] [Fintype D] [Fintype I]

/-- A paid edge collects the routes in its path set. The coefficient includes
both edge length and index multiplier. -/
structure Edges (T D I : Type*) where
  path : I → Finset (T × D)
  coeff : I → ℝ
  price : I → ℝ

/-- Reward from one offer in a routed allocation. -/
def pay (e : Edges T D I) (δ ω : ℝ) (x : T → D → ℝ) :=
  ∑ i, e.coeff i * offerReward δ ω (routeFlow () (e.path i) (fun _ ↦ x), e.price i)

omit [Fintype T] [Fintype D] in
/-- Agreement with the allocation objective when edges are indexed by offer. -/
theorem sum_pay {O : Type*} [Fintype O] (δ : ℝ) (ω : O → ℝ)
    (e : O → Edges T D I) (z : O → T → D → ℝ) :
    ∑ o, pay (e o) δ (ω o) (z o) =
      routeReward δ ω (Prod.fst : O × I → O) (fun i ↦ (e i.1).path i.2)
        (fun i ↦ (e i.1).coeff i.2) (fun i ↦ (e i.1).price i.2) z := by
  rw [routeReward, Fintype.sum_prod_type]
  rfl

open scoped Classical

/-- Code estimates in weighted lengths. The first bound sums the reference
weights over edges. The two route bounds control length and prefix loss. -/
structure Code (e : Edges T D I) (x : T → D → ℝ) (b : I → ℝ) (C r B : ℝ) : Prop where
  coeff : ∀ i, 0 ≤ e.coeff i
  price : ∀ i, e.price i ∈ priceRange
  pos : ∀ i, 0 < b i
  kraft : ∑ i, e.coeff i * b i ≤ C * r
  length : ∀ j : T × D, 0 < x j.1 j.2 →
    ∑ i, (if j ∈ e.path i then e.coeff i else 0) ≤ C * r
  prefixLoss : ∀ j : T × D, 0 < x j.1 j.2 →
    ∑ i, (if j ∈ e.path i then e.coeff i * loss (b i) else 0) ≤ C * B

omit [Fintype T] [Fintype D] in
/-- Convert levelwise subprobability codes to the weighted hypotheses.
At each depth a positive route visits at most one paid edge. Padded indices
can be assigned separate depths of length zero. -/
theorem Code.of_levels {J : Type*} [Fintype J] (level : I → J) (length : J → ℝ)
    {e : Edges T D I} {x : T → D → ℝ} {b : I → ℝ} {C r B : ℝ}
    (hn : ∀ j, 0 ≤ length j) (ht : ∑ j, length j ≤ C * r)
    (hw : ∀ i, 0 ≤ e.coeff i) (he : ∀ i, e.coeff i ≤ length (level i))
    (hp : ∀ i, e.price i ∈ priceRange) (hb : ∀ i, 0 < b i)
    (hk : ∀ j, ∑ i with level i = j, b i ≤ 1)
    (ho : ∀ a : T × D, 0 < x a.1 a.2 → ∀ j,
      ∑ i with level i = j, (if a ∈ e.path i then (1 : ℝ) else 0) ≤ 1)
    (hl : ∀ a : T × D, 0 < x a.1 a.2 →
      ∑ i, (if a ∈ e.path i then e.coeff i * loss (b i) else 0) ≤ C * B) :
    Code e x b C r B := by
  have aux (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
      (ht' : ∀ j, ∑ i with level i = j, f i ≤ 1) :
      ∑ i, e.coeff i * f i ≤ C * r := by
    rw [← sum_fiberwise univ level]
    apply le_trans _ ht
    refine sum_le_sum fun j _ ↦ ?_
    calc
      _ ≤ ∑ i with level i = j, length j * f i := by
        refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (hf i)
        exact (he i).trans_eq (congrArg length (mem_filter.mp hi).2)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (hn j) (ht' j)
  refine ⟨hw, hp, hb, aux b (fun i ↦ (hb i).le) hk, ?_, hl⟩
  intro a ha
  simpa only [mul_ite, mul_one, mul_zero] using
    aux (fun i ↦ if a ∈ e.path i then 1 else 0) (fun i ↦ by split <;> simp) (ho a ha)

private theorem routes_le (e : Edges T D I) (x : T → D → ℝ) (w : I → ℝ)
    (hx : ∀ t d, 0 ≤ x t d) {M : ℝ}
    (h : ∀ j : T × D, 0 < x j.1 j.2 →
      ∑ i, (if j ∈ e.path i then w i else 0) ≤ M) :
    ∑ i, w i * routeFlow () (e.path i) (fun _ ↦ x) ≤ M * ∑ t, ∑ d, x t d := by
  classical
  rw [← Fintype.sum_prod_type (fun j : T × D ↦ x j.1 j.2), mul_sum]
  unfold routeFlow
  simp_rw [mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [show e.path i = univ.filter (· ∈ e.path i) by ext; simp, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  rcases (hx j.1 j.2).eq_or_lt with he|he
  · simp [← he]
  simpa only [sum_mul, ite_mul, zero_mul] using mul_le_mul_of_nonneg_right (h j he) he.le

/-- Explicit factor in the single-offer estimate. -/
def factor (δ C : ℝ) := 6 * (100 / δ + 3) * C

/-- The event price (5). No lower bound on allocated mass is required. -/
theorem offer_bound {e : Edges T D I} {x : T → D → ℝ} {b : I → ℝ}
    {δ C r B ω p : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hB : r ≤ B)
    (hw : 0 < ω) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : ∀ t d, 0 ≤ x t d)
    (hcap : ∑ t, ∑ d, x t d ≤ 2 * ω * p) (hc : Code e x b C r B) :
    pay e δ ω x ≤ factor δ C * (ω * (p * B + r * negMulLog p)) := by
  have len := (routes_le e x e.coeff hx hc.length).trans
    (mul_le_mul_of_nonneg_left hcap (mul_nonneg hC hr))
  have H := hr.trans hB
  have pref := (routes_le e x _ hx hc.prefixLoss).trans
    (mul_le_mul_of_nonneg_left hcap (mul_nonneg hC H))
  rcases hp.1.eq_or_lt with h|h
  · have hz : ∀ t d, x t d = 0 := by
      intro t d
      have ht := single_le_sum (f := fun t ↦ ∑ d, x t d)
        (fun t _ ↦ sum_nonneg fun d _ ↦ hx t d) (mem_univ t)
      have hd' := single_le_sum (f := x t) (fun d _ ↦ hx t d) (mem_univ d)
      exact le_antisymm (by linarith [hd'.trans (ht.trans hcap), congrArg (2 * ω * ·) h])
        (hx t d)
    simp [pay, routeFlow, hz, offerReward, flowEntropy, ← h]
  let A := 100 / δ
  have ha : 0 ≤ A := by unfold A; positivity
  have hl := loss_nonneg hp
  have hlen := mul_le_mul_of_nonneg_left len (show 0 ≤ A * (1 + loss p) + 3 by positivity)
  have hpref := mul_le_mul_of_nonneg_left pref ha
  have hk := mul_le_mul_of_nonneg_left hc.kraft (show 0 ≤ A * (2 * ω * p) by positivity)
  calc
    _ ≤ (A * (1 + loss p) + 3) * (∑ i, e.coeff i * routeFlow () (e.path i) (fun _ ↦ x)) +
        A * (∑ i, e.coeff i * loss (b i) * routeFlow () (e.path i) (fun _ ↦ x)) +
        A * (2 * ω * p) * (∑ i, e.coeff i * b i) := by
      simp only [pay, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      have he := edge_bound hd hw h
        (show 0 ≤ routeFlow () (e.path i) (fun _ ↦ x) from sum_nonneg fun j _ ↦ hx j.1 j.2)
        (hc.price i) (hc.pos i)
      exact (mul_le_mul_of_nonneg_left he (hc.coeff i)).trans_eq (by unfold A; ring)
    _ ≤ _ := by
      rw [show negMulLog p = p * loss p by unfold negMulLog loss; ring]
      change _ ≤ 6 * (A + 3) * C * _
      have hr' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (2*A+3)*C*(2*ω*p) by positivity)
      linarith only [hlen,hpref,hk,hr', show 0 ≤ (4*A+18)*C*ω*p*r*loss p by positivity,
        show 0 ≤ 12*C*ω*p*B by positivity]

variable {O N : Type*} [Fintype O] [Fintype N]

/-- Delete the new offers without changing any older route. -/
theorem delete_row {edge : O ⊕ N → T → Prop} {s : O ⊕ N → ℝ} {q q' : T → ℝ}
    {allowed : O ⊕ N → T → D → Prop} {z : O ⊕ N → T → D → ℝ}
    (hz : Routed edge s q' allowed z) (room : ∀ t, q' t ≤ q t) :
    Routed (fun o : O ↦ edge (.inl o)) (fun o ↦ s (.inl o)) q
      (fun o ↦ allowed (.inl o)) (fun o ↦ z (.inl o)) := by
  refine ⟨fun o ↦ hz.nonneg (.inl o), fun o ↦ hz.support (.inl o),
    fun o ↦ hz.feasible.nonneg (.inl o), fun o ↦ hz.feasible.support (.inl o),
    fun o ↦ hz.feasible.offer (.inl o), fun t ↦ ?_⟩
  have h := (hz.feasible.terminal t).trans (room t)
  rw [Fintype.sum_sum_type] at h
  exact (le_add_of_nonneg_right
    (sum_nonneg fun o _ ↦ hz.feasible.nonneg (.inr o) t)).trans h

end OnlineMetricMatching.PathAllocation.RowCharge
