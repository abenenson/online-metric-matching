module

public import OnlineMetricMatching.PathAllocation.Lift.Allocation

/-!
# Price changes along paid routes

`PaidChain` records the actual consecutive steps, including any direct extension.
`LiftRoutes.reward_change` distributes each aggregate reward increment back to
its routes and cancels all internal prices.
-/

@[expose] public section
noncomputable section

open Finset Set

namespace OnlineMetricMatching.PathAllocation

variable {V O I : Type*} [Fintype V] [Fintype O] [Fintype I]

/-- Edge multipliers along a route. -/
def liftCoeff (δ : ℝ) (j : ℕ) := ((1 + δ) / (1 - δ)) ^ j

/-- The last downward price charge on a route of at most `J+2` steps. -/
def endCoeff (δ : ℝ) (J : ℕ) := liftCoeff δ (J+1) * (1 + δ)

theorem liftCoeff_pos {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) (j : ℕ) :
    0 < liftCoeff δ j :=
  pow_pos (div_pos (by positivity) (sub_pos.mpr hu)) _

theorem endCoeff_pos {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) (J : ℕ) :
    0 < endCoeff δ J :=
  mul_pos (liftCoeff_pos hd hu _) (by positivity)

/-- Each terminal and endpoint is a vertex. The path of a step lists exactly
the pairs using that step. Each offer has its own copy of the steps. -/
structure LiftRoutes (V O I : Type*) where
  src : I → V
  dst : I → V
  len : I → ℝ
  level : I → ℕ
  path : I → Finset (V × V)
  terminals : Finset V
  allowed : V → V → Prop
  edge : O → V → Prop
  cap : O → ℝ
  weight : O → ℝ

/-- Nonempty consecutive paid edges from `u`, indexed by final vertex,
last level and the exact set of traversed indices. -/
inductive PaidChain (R : LiftRoutes V O I) (u : V) : V → ℕ → Finset I → Prop
  | first (i : I) (hs : R.src i = u) (hl : R.level i = 0) :
      PaidChain R u (R.dst i) 0 {i}
  | snoc {n : ℕ} {s : Finset I} (i : I) (p : PaidChain R u (R.src i) n s)
      (hl : R.level i = n+1) (hi : i ∉ s) :
      PaidChain R u (R.dst i) (n+1) (s.cons i hi)

namespace LiftRoutes

variable (R : LiftRoutes V O I) {δ : ℝ} {u : V} {S dead : Finset V} {J : ℕ}
  {q f g : V → ℝ} {z : O → V → V → ℝ}

open scoped Classical

/-- The paid steps seen by one allocation choice. -/
def steps (t d : V) := univ.filter fun i ↦ (t,d) ∈ R.path i

/-- Structural requirements for a family of routes at one cell. -/
structure Valid (u : V) (S dead : Finset V) (J : ℕ) : Prop where
  pos : ∀ i, 0 < R.len i
  cap_le : ∀ o, R.cap o ≤ 2 * R.weight o
  available : ∀ o t, R.edge o t → ∃ d, R.allowed t d
  chain : ∀ t d, R.allowed t d → ∃ n ≤ J+1, PaidChain R u d n (R.steps t d)
  ends : ∀ t d, R.allowed t d → d ∈ S ∨ (d = t ∧ t ∈ R.terminals ∧ t ∈ dead)

/-- Prices are normalized with the parent first on the reward side. -/
def quote (f : V → ℝ) (i : I) := (f (R.src i) - f (R.dst i)) / R.len i

/-- All paid steps obey the Lipschitz constraint, including direct steps. -/
def Fits (f : V → ℝ) := ∀ i, R.quote f i ∈ priceRange

/-- Feasible routes with terminal capacities given by the count means. -/
def Plans (q : V → ℝ) : Set (O → V → V → ℝ) :=
  {z | Routed R.edge R.cap q (fun _ ↦ R.allowed) z}

/-- Reward summed over paid steps and offers. -/
def reward (δ : ℝ) (f : V → ℝ) :=
  routeReward δ R.weight (Prod.fst : O × I → O) (fun i ↦ R.path i.2)
    (fun i ↦ liftCoeff δ (R.level i.2) * R.len i.2) (fun i ↦ R.quote f i.2)

/-- A maximizing plan includes the choice of extension flows. -/
def Best (δ : ℝ) (q f : V → ℝ) (z : O → V → V → ℝ) :=
  z ∈ R.Plans q ∧ IsMaxOn (R.reward δ f) (R.Plans q) z

variable {R}

theorem half (h : R.Valid u S dead J) (hd : 0 < δ) (hu : δ < 1)
    (hf : R.Fits f) (hz : R.Best δ q f z) {W : ℝ}
    (cover : ∃ y, Feasible R.edge R.cap q y ∧ W ≤ allocated y) :
    W / 2 ≤ allocated (collapse z) := by
  refine half_of_routeReward_max (owner := Prod.fst (β := I))
    (path := fun i ↦ R.path i.2) hd hu.le h.cap_le
    (fun i ↦ mul_pos (liftCoeff_pos hd hu (R.level i.2)) (h.pos i.2))
    (fun i ↦ hf i.2) h.available ?_ hz.1 hz.2 cover
  intro o t d ha
  obtain ⟨n, _, hc⟩ := h.chain t d ha
  have hn : (R.steps t d).Nonempty := by
    generalize R.steps t d = s at *
    cases hc with
    | first i _ _ => exact ⟨i, mem_singleton_self _⟩
    | snoc i _ _ _ => exact ⟨i, mem_cons_self _ _⟩
  obtain ⟨i, hi⟩ := hn
  exact ⟨(o,i), rfl, (mem_filter.mp hi).2⟩

private def toll (δ : ℝ) (R : LiftRoutes V O I) (a : V → ℝ) (i : I) :=
  liftCoeff δ (R.level i) * ((1 - δ) * a (R.src i) - (1 + δ) * a (R.dst i))

omit [Fintype V] [Fintype O] [Fintype I] in
private lemma chain_sum (hu : δ < 1) {a : V → ℝ}
    {d : V} {n : ℕ} {s : Finset I} (p : PaidChain R u d n s) :
    ∑ i ∈ s, toll δ R a i =
      (1 - δ) * a u - liftCoeff δ n * (1 + δ) * a d := by
  induction p with
  | first i hs hl => simp [toll, hs, hl, liftCoeff]
  | @snoc n s i _ hl hi ih =>
    rw [sum_cons, ih]
    have he : liftCoeff δ (n+1) * (1 - δ) = liftCoeff δ n * (1 + δ) := by
      unfold liftCoeff
      rw [pow_succ, mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
    unfold toll
    rw [hl]
    linear_combination a (R.src i) * he

omit [Fintype V] [Fintype O] in
private lemma step_change (h : R.Valid u S dead J) (hd : 0 < δ) (hu : δ < 1)
    (hf : R.Fits f) (hg : R.Fits g) (hl : f ≤ g) (i : I) (ω y : ℝ) (hy : 0 ≤ y) :
    toll δ R (g - f) i * y ≤
      liftCoeff δ (R.level i) * R.len i * offerReward δ ω (y, R.quote g i) -
      liftCoeff δ (R.level i) * R.len i * offerReward δ ω (y, R.quote f i) := by
  obtain ⟨b, hb, he⟩ := offerReward_increment hd.le (hg i) (hf i) ω y
  rw [← mul_sub, he]
  have hc : R.len i * (R.quote g i - R.quote f i) =
      (g - f) (R.src i) - (g - f) (R.dst i) := by
    simp only [quote, Pi.sub_apply, mul_sub, mul_div_cancel₀ _ (h.pos i).ne']
    ring
  have hi := sub_le_sub
    (mul_le_mul_of_nonneg_right hb.1 (sub_nonneg.mpr (hl (R.src i))))
    (mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr (hl (R.dst i))))
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (liftCoeff_pos hd hu (R.level i)).le) hy).trans
  simp only [Pi.sub_apply] at hc
  exact le_of_eq (by linear_combination -liftCoeff δ (R.level i) * b * y * hc)

/-- Dead terminal set for one cell. -/
def losses (R : LiftRoutes V O I) (dead : Finset V) := R.terminals ∩ dead

omit [Fintype O] in
private lemma distribute (o : O) (a : I → ℝ) :
    ∑ i, a i * routeFlow o (R.path i) z =
      ∑ t, ∑ d, (∑ i ∈ R.steps t d, a i) * z o t d := by
  let F (j : V × V) := (∑ i ∈ R.steps j.1 j.2, a i) * z o j.1 j.2
  rw [← show ∑ j, F j = _ from Fintype.sum_prod_type F]
  unfold F steps routeFlow
  simp only [mul_sum, sum_mul]
  apply sum_comm'
  simp

omit [Fintype V] [Fintype O] in
private lemma route_bound (h : R.Valid u S dead J) (hd : 0 < δ) (hu : δ < 1)
    (hl : f ≤ g) (hs : ∀ w ∈ S, g w = f w) {t d : V} (ha : R.allowed t d) :
    (1 - δ) * (g - f) u -
      (if t ∈ R.losses dead then endCoeff δ J * (g - f) t else 0) ≤
      ∑ i ∈ R.steps t d, toll δ R (g - f) i := by
  obtain ⟨n, hn, hp⟩ := h.chain t d ha
  rw [chain_sum hu hp]
  apply sub_le_sub_left
  rcases h.ends t d ha with hd' | ⟨rfl, ht, hdead⟩
  · rw [Pi.sub_apply, hs d hd', sub_self, mul_zero]
    split
    · exact mul_nonneg (endCoeff_pos hd hu J).le (sub_nonneg.mpr (hl t))
    · exact le_rfl
  · rw [ite_eq_left (show d ∈ R.losses dead from mem_inter.mpr ⟨ht, hdead⟩)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hl d))
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 1 + δ)
    exact pow_le_pow_right₀ ((one_le_div (sub_pos.mpr hu)).mpr (by linarith)) hn

/-- Fixed flows finance the price rise at the start. The only remaining cost
is bounded using the actual terminal capacities. -/
theorem reward_change (h : R.Valid u S dead J) (hd : 0 < δ) (hu : δ < 1)
    (hf : R.Fits f) (hg : R.Fits g) (hl : f ≤ g) (hs : ∀ w ∈ S, g w = f w)
    (hz : z ∈ R.Plans q) :
    (1 - δ) * (g - f) u * allocated (collapse z) -
      ∑ t ∈ R.losses dead, endCoeff δ J * (g - f) t * q t ≤
      R.reward δ g z - R.reward δ f z := by
  let A := (1 - δ) * (g - f) u
  let B (t : V) := if t ∈ R.losses dead then endCoeff δ J * (g - f) t else 0
  have hb : ∀ t, 0 ≤ B t := by
    intro t
    unfold B
    split
    · exact mul_nonneg (endCoeff_pos hd hu J).le (sub_nonneg.mpr (hl t))
    · exact le_rfl
  have hr : ∑ t, B t * ∑ o, collapse z o t ≤
      ∑ t ∈ R.losses dead, endCoeff δ J * (g - f) t * q t := by
    apply le_trans (b := ∑ t, B t * q t)
    · exact sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hz.feasible.terminal t) (hb t)
    · simp [B, ite_mul]
  apply (sub_le_sub_left hr _).trans
  unfold allocated reward routeReward
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  simp only [mul_sum]
  rw [sum_comm (f := fun t o ↦ B t * collapse z o t), ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun o _ ↦ ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply le_trans (b := ∑ i, toll δ R (g - f) i * routeFlow o (R.path i) z)
  · rw [distribute]
    refine sum_le_sum fun t _ ↦ ?_
    rw [← sub_mul, collapse, mul_sum]
    refine sum_le_sum fun d _ ↦ ?_
    by_cases ha : R.allowed t d
    · exact mul_le_mul_of_nonneg_right (route_bound h hd hu hl hs ha) (hz.nonneg o t d)
    · simp [hz.support o t d ha]
  · exact sum_le_sum fun i _ ↦ step_change h hd hu hf hg hl i _ _
      (hz.routeFlow_mem o _ (h.cap_le o)).1

end LiftRoutes
end OnlineMetricMatching.PathAllocation
