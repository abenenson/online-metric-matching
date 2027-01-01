module

public import OnlineMetricMatching.PathAllocation.Lift.LiftOpt
public import OnlineMetricMatching.PathAllocation.Lift.LiftPrice

/-!
# Lifting the price value

`lift_mono` compares independently maximized values. `largestExtension_mono`
specializes it to the largest extension of the live prices. `lift_with_error`
keeps the residuals from imperfect child balances and allocation coverage.
-/

@[expose] public section
noncomputable section

open Finset Set
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

/-- Discounts and the routes available for the current live support. -/
structure LiftState (V O I : Type*) where
  S : Finset V
  dead : Finset V
  count : V → ℕ
  routes : V → LiftRoutes V O I

/-- Numerical conditions on the parameters. The last inequality pays for
all terminal occurrences, including the worst discount ratio. -/
structure LiftBudget (β δ ρ : ℝ) (J : ℕ) : Prop where
  beta : 0 < β
  delta : 0 < δ
  small : δ ≤ 1/2
  rho : 0 < ρ
  unit : ρ ≤ 1
  budget : 8 * β * endCoeff δ J * (J + 1 : ℝ) ≤ (1 - ρ) * ρ ^ J

variable {V N O I : Type*} [Fintype V] [Fintype N] [Fintype O] [Fintype I]
  {T : LiftTree V N} {A : LiftState V O I} {J : ℕ} {β δ ρ : ℝ}
  {f g e b : V → ℝ} {z y : V → O → V → V → ℝ}

/-- Local tree and route data. Dead ancestor counts advance on leaving
a dead vertex. The two terminal bounds are purely combinatorial. -/
structure LiftData (T : LiftTree V N) (A : LiftState V O I) (J : ℕ) : Prop where
  tree : T.Valid
  root : A.count T.root = 0
  child : ∀ v ∈ T.edges, A.count v =
    A.count (T.parent v) + if T.parent v ∈ A.dead then 1 else 0
  routes : ∀ v ∈ T.edges, (A.routes v).Valid (T.parent v) A.S A.dead J
  length : ∀ v ∈ T.edges, ∀ i,
    T.dist ((A.routes v).src i) ((A.routes v).dst i) ≤ (A.routes v).len i
  gap : ∀ v ∈ T.edges, ∀ t ∈ (A.routes v).terminals, A.count t ≤ A.count v + J
  multiplicity : ∀ t, (T.edges.filter (fun v ↦ t ∈ (A.routes v).terminals)).card ≤ J+1

/-- Child mass may exceed the parent's mean by at most `e w`.
At leaves the sum is empty. -/
def ChildBalance (T : LiftTree V N) (e : V → ℝ) :=
  ∀ w, ∑ v ∈ T.edges with T.parent v = w, T.mean v ≤ T.mean w + e w

/-- Per-cell maximizers at the given prices. -/
def LiftBest (T : LiftTree V N) (A : LiftState V O I) (δ : ℝ)
    (f : V → ℝ) (z : V → O → V → V → ℝ) :=
  ∀ v ∈ T.edges, (A.routes v).Best δ T.mean f (z v)

/-- Value at explicit plans. For `LiftBest` plans this is the maximized value. -/
def liftValue (T : LiftTree V N) (A : LiftState V O I) (β δ ρ : ℝ)
    (f : V → ℝ) (z : V → O → V → V → ℝ) :=
  T.mass * f T.root + ∑ v ∈ T.edges,
    (T.term β (ρ ^ A.count v) f v +
      8 * β * ρ ^ A.count v * (A.routes v).reward δ f (z v))

/-- Loss permitted by the two local errors. -/
def liftError (T : LiftTree V N) (A : LiftState V O I) (β δ ρ : ℝ)
    (f g e b : V → ℝ) :=
  (∑ w, ρ ^ A.count w * e w * (g - f) w) +
    ∑ v ∈ T.edges, 8 * β * ρ ^ A.count v * ((1 - δ) * (g - f) (T.parent v) * b v)

theorem LiftBudget.lt_one (p : LiftBudget β δ ρ J) : δ < 1 := by linarith [p.small]

omit [Fintype O] [Fintype N] in
theorem LiftData.fits (h : LiftData T A J) (hf : PriceLip T.dist f)
    {v : V} (hv : v ∈ T.edges) : (A.routes v).Fits f := fun i ↦
  priceRange_of_dist hf ((h.routes v hv).pos i) (h.length v hv i)
    ((h.tree.symm _ _).le.trans (h.length v hv i))

omit [Fintype O] [Fintype N] in
/-- The exact ratio needed at a dead terminal. -/
theorem LiftData.discount (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    {v t : V} (hv : v ∈ T.edges) (ht : t ∈ (A.routes v).terminals) :
    ρ ^ A.count v * ρ ^ J ≤ ρ ^ A.count t := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one p.rho.le p.unit (h.gap v hv t ht)

private def reserve (A : LiftState V O I) (ρ : ℝ) (w : V) :=
  if w ∈ A.dead then (1 - ρ) * ρ ^ A.count w else 0

omit [Fintype O] in
private lemma child_bound (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (he : ChildBalance T e) (ep : 0 ≤ e) (w : V) :
    ∑ v ∈ T.edges with T.parent v = w, ρ ^ A.count v * T.mean v ≤
      ρ ^ A.count w * T.mean w + ρ ^ A.count w * e w - reserve A ρ w * T.mean w := by
  let c := ρ ^ (A.count w + if w ∈ A.dead then 1 else 0)
  have hc : 0 ≤ c := pow_nonneg p.rho.le _
  have eq : c = ρ ^ A.count w - reserve A ρ w := by
    unfold c reserve
    split
    · rw [pow_succ]
      ring
    · simp
  have hp : 0 ≤ reserve A ρ w := by
    unfold reserve
    split
    · exact mul_nonneg (sub_nonneg.mpr p.unit) (pow_nonneg p.rho.le _)
    · exact le_rfl
  apply le_trans (b := c * ∑ v ∈ T.edges with T.parent v = w, T.mean v)
  · rw [mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    rw [h.child v (mem_filter.mp hv).1, (mem_filter.mp hv).2]
  · apply (mul_le_mul_of_nonneg_left (he w) hc).trans
    rw [eq]
    linarith [mul_nonneg hp (show 0 ≤ e w from ep w)]

omit [Fintype O] in
private lemma linear_change (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (he : ChildBalance T e) (ep : 0 ≤ e) {a : V → ℝ} (ha : 0 ≤ a) :
    ∑ w, reserve A ρ w * T.mean w * a w ≤
      T.mass * a T.root +
      (∑ v ∈ T.edges, (ρ ^ A.count v * T.mean v * a v -
        ρ ^ A.count v * T.mean v * a (T.parent v))) +
      ∑ w, ρ ^ A.count w * e w * a w := by
  have incoming := add_sum_erase univ
    (fun w ↦ ρ ^ A.count w * T.mean w * a w) (mem_univ T.root)
  rw [h.root, pow_zero, one_mul, show T.mean T.root = T.mass by simp [LiftTree.mean]]
    at incoming
  change T.mass * a T.root + (∑ w ∈ T.edges, ρ ^ A.count w * T.mean w * a w) = _ at incoming
  rw [sum_sub_distrib, ← add_sub_assoc, incoming,
    ← sum_fiberwise T.edges T.parent (fun v ↦ ρ ^ A.count v * T.mean v * a (T.parent v)),
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  have hw := mul_le_mul_of_nonneg_right (child_bound h p he ep w) (show 0 ≤ a w from ha w)
  have eq : ∑ v ∈ T.edges with T.parent v = w, ρ ^ A.count v * T.mean v * a (T.parent v) =
      (∑ v ∈ T.edges with T.parent v = w, ρ ^ A.count v * T.mean v) * a w := by
    rw [sum_mul]
    exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
  rw [eq]
  linarith

omit [Fintype O] in
private lemma terminal_total (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    {a : V → ℝ} (ha : 0 ≤ a) :
    (∑ v ∈ T.edges, 8 * β * ρ ^ A.count v *
      ∑ t ∈ (A.routes v).losses A.dead, endCoeff δ J * a t * T.mean t) ≤
    ∑ w, reserve A ρ w * T.mean w * a w := by
  let C := 8 * β * endCoeff δ J / ρ ^ J
  have hr := p.rho
  have hb := p.beta
  have hc := endCoeff_pos p.delta p.lt_one J
  have cp : 0 ≤ C := by unfold C; positivity
  have cb : (J + 1 : ℝ) * C ≤ 1 - ρ := by
    unfold C
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact p.budget
  simp only [mul_sum]
  rw [sum_comm' (t' := A.dead)
    (s' := fun t ↦ T.edges.filter (fun v ↦ t ∈ (A.routes v).terminals))
    (by intro v t; simp [LiftRoutes.losses, and_assoc])]
  have key (w : V) (hw : w ∈ A.dead) :
      reserve A ρ w = (1 - ρ) * ρ ^ A.count w := ite_eq_left hw
  apply le_trans (b := ∑ w ∈ A.dead, reserve A ρ w * T.mean w * a w)
  · refine sum_le_sum fun t ht ↦ ?_
    rw [key t ht]
    let F := T.edges.filter (fun v ↦ t ∈ (A.routes v).terminals)
    have hq := h.tree.nonneg t
    have hp : 0 ≤ a t := ha t
    apply le_trans (b := ∑ _v ∈ F, C * ρ ^ A.count t * T.mean t * a t)
    · refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨hv, ht'⟩ := mem_filter.mp hv
      have H : 8 * β * ρ ^ A.count v * endCoeff δ J ≤ C * ρ ^ A.count t := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (h.discount p hv ht') cp)
        unfold C
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact le_of_eq (by ring)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hq) hp)
    · rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      have hn : (F.card : ℝ) ≤ J + 1 := by exact_mod_cast h.multiplicity t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn cp).trans cb)
          (pow_nonneg hr.le _)) hq) hp
  · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hw
    simp [reserve, hw]

private lemma start_payment (p : LiftBudget β δ ρ J) {W x r a l : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (ha : 0 ≤ a) (hl : 0 ≤ l) (hw : W/2 - r ≤ x) :
    l * (β * (3/2) * W * a) ≤ 8 * β * l * ((1 - δ) * a * x) +
      8 * β * l * ((1 - δ) * a * r) := by
  have h : 3 / 2 * W ≤ 8 * (1 - δ) * (x + r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p.small) (add_nonneg hx hr)]
  linear_combination mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg p.beta.le hl) ha)

/-- Feasibility at all nonroot vertices, without any price optimality. -/
def LiftPlans (T : LiftTree V N) (A : LiftState V O I) (z : V → O → V → V → ℝ) :=
  ∀ v ∈ T.edges, z v ∈ (A.routes v).Plans T.mean

theorem LiftBest.plans (hz : LiftBest T A δ f z) : LiftPlans T A z :=
  fun v hv ↦ (hz v hv).1

private lemma cell_change (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g)
    (hs : ∀ w ∈ A.S, g w = f w) (hz : LiftPlans T A z) (hy : LiftBest T A δ g y)
    {v : V} (hv : v ∈ T.edges) (bp : 0 ≤ b v)
    (hw : T.variation v / 2 - b v ≤ allocated (collapse (z v))) :
    let l := ρ ^ A.count v
    let R := A.routes v
    l * T.mean v * (g - f) v - l * T.mean v * (g - f) (T.parent v) -
      8 * β * l * (∑ t ∈ R.losses A.dead, endCoeff δ J * (g - f) t * T.mean t) ≤
    (T.term β l g v + 8 * β * l * R.reward δ g (y v)) -
      (T.term β l f v + 8 * β * l * R.reward δ f (z v)) +
      8 * β * l * ((1 - δ) * (g - f) (T.parent v) * b v) := by
  intro l R
  have hl : 0 ≤ l := pow_nonneg p.rho.le _
  have hz' := hz v hv
  have hm : R.reward δ g (z v) ≤ R.reward δ g (y v) := (hy v hv).2 hz'
  have hx : 0 ≤ allocated (collapse (z v)) :=
    sum_nonneg fun o _ ↦ sum_nonneg fun t _ ↦ hz'.feasible.nonneg o t
  have hc := LiftRoutes.reward_change (h.routes v hv) p.delta p.lt_one
    (h.fits hf hv) (h.fits hg hv) le hs hz'
  have hd := hc.trans (sub_le_sub hm le_rfl)
  have hk : 0 ≤ 8 * β * l := mul_nonneg (mul_nonneg (by norm_num) p.beta.le) hl
  have hp := start_payment p hx bp (show 0 ≤ (g - f) (T.parent v) from
    sub_nonneg.mpr (le _)) hl hw
  have ht := LiftTree.tail_change h.tree hv p.beta hl hf hg le
  unfold R at *
  linear_combination ht + hp + mul_le_mul_of_nonneg_left hd hk

/-- Quantitative comparison with separate errors in child mass and allocated mass.
Only the new plan must maximize. The original plan may be approximate. -/
theorem lift_with_error (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g)
    (hs : ∀ w ∈ A.S, g w = f w) (hz : LiftPlans T A z) (hy : LiftBest T A δ g y)
    (he : ChildBalance T e) (ep : 0 ≤ e) (bp : 0 ≤ b)
    (hw : ∀ v ∈ T.edges, T.variation v / 2 - b v ≤ allocated (collapse (z v))) :
    liftValue T A β δ ρ f z ≤ liftValue T A β δ ρ g y + liftError T A β δ ρ f g e b := by
  have ha : 0 ≤ g - f := sub_nonneg.mpr le
  have H := (terminal_total h p ha).trans (linear_change h p he ep ha)
  have C := sum_le_sum fun v hv ↦ cell_change h p hf hg le hs hz hy hv (bp v) (hw v hv)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib (f := fun v ↦
    T.term β (ρ ^ A.count v) g v + 8 * β * ρ ^ A.count v *
      (A.routes v).reward δ g (y v))] at C
  unfold liftValue liftError
  rw [Pi.sub_apply, mul_sub] at H
  linarith only [H, C]

/-- A feasible comparator at each cell covering the count variation. -/
def LiftCoverage (T : LiftTree V N) (A : LiftState V O I) :=
  ∀ v ∈ T.edges, ∃ x, Feasible (A.routes v).edge (A.routes v).cap T.mean x ∧
    T.variation v ≤ allocated x

/-- Choose all routed maximizers anew, using the original coverage witnesses
only to show nonnegativity of the offer caps. -/
theorem LiftCoverage.exists_best (cover : LiftCoverage T A) (tree : T.Valid)
    (δ : ℝ) (g : V → ℝ) : ∃ y, LiftBest T A δ g y := by
  have H (v : V) : ∃ u, v ∈ T.edges → (A.routes v).Best δ T.mean g u := by
    by_cases hv : v ∈ T.edges
    · obtain ⟨x, hx, _⟩ := cover v hv
      have hc (o : O) := (sum_nonneg (s := univ) fun t _ ↦ hx.nonneg o t).trans (hx.offer o)
      obtain ⟨u, hu⟩ := (A.routes v).exists_best T.mean hc tree.nonneg δ g
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose y hy using H
  exact ⟨y, hy⟩

/-- Raising prices off the live support cannot decrease the maximized value.
Coverage is for a feasible allocation, with no optimality requirement. -/
theorem lift_mono (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g)
    (hs : ∀ w ∈ A.S, g w = f w) (hz : LiftBest T A δ f z) (hy : LiftBest T A δ g y)
    (he : ChildBalance T 0) (cover : LiftCoverage T A) :
    liftValue T A β δ ρ f z ≤ liftValue T A β δ ρ g y := by
  have hw (v : V) (hv : v ∈ T.edges) :
      T.variation v / 2 - (0 : V → ℝ) v ≤ allocated (collapse (z v)) := by
    rw [Pi.zero_apply, sub_zero]
    exact LiftRoutes.half (h.routes v hv) p.delta p.lt_one (h.fits hf hv) (hz v hv)
      (cover v hv)
  simpa [liftError] using lift_with_error h p hf hg le hs hz.plans hy he le_rfl le_rfl hw

/-- Lift to the largest extension and reoptimize. Both the supply pairing
and the pure reply minimum use only prices on the original live support. -/
theorem largestExtension_mono (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) (hn : A.S.Nonempty) (hz : LiftBest T A δ f z)
    (he : ChildBalance T 0) (cover : LiftCoverage T A) :
    let g := largestExtension T.dist f A.S hn
    PriceLip T.dist g ∧ f ≤ g ∧ (∀ w ∈ A.S, g w = f w) ∧
    (∀ r : V → ℝ, ∑ w ∈ A.S, r w * g w = ∑ w ∈ A.S, r w * f w) ∧
    (∀ x, A.S.inf' hn (fun w ↦ g w + T.dist x w / 2) =
      A.S.inf' hn (fun w ↦ f w + T.dist x w / 2)) ∧
    ∃ y, LiftBest T A δ g y ∧ liftValue T A β δ ρ f z ≤ liftValue T A β δ ρ g y := by
  intro g
  obtain ⟨hg, le, hs, _⟩ := largestExtension_spec h.tree.self h.tree.tri hf hn
  obtain ⟨y, hy⟩ := cover.exists_best h.tree δ g
  refine ⟨hg, le, hs, ?_, ?_, y, hy, lift_mono h p hf hg le hs hz hy he cover⟩
  · exact fun r ↦ sum_congr rfl fun w hw ↦ by rw [show g w = _ from hs w hw]
  · intro x
    exact inf'_congr hn rfl fun w hw ↦ by rw [show g w = _ from hs w hw]

/-- A common shift affects only the root term. -/
theorem liftValue_shift (T : LiftTree V N) (A : LiftState V O I) (β δ ρ : ℝ)
    (f : V → ℝ) (z : V → O → V → V → ℝ) (c : ℝ) :
    liftValue T A β δ ρ (fun v ↦ f v + c) z =
      liftValue T A β δ ρ f z + T.mass * c := by
  simp only [liftValue, LiftTree.term, LiftTree.slope, LiftRoutes.reward,
    LiftRoutes.quote, add_sub_add_right_eq_sub]
  ring

/-- Pairing against the remaining supply cancels the price shift, in
particular when subtracting the root price after extending. -/
theorem liftValue_pair_shift (T : LiftTree V N) (A : LiftState V O I) (β δ ρ : ℝ)
    (f : V → ℝ) (z : V → O → V → V → ℝ) (c : ℝ) (r : V → ℝ)
    (hm : ∑ w ∈ A.S, r w = T.mass) :
    liftValue T A β δ ρ (fun v ↦ f v + c) z - ∑ w ∈ A.S, r w * (f w + c) =
      liftValue T A β δ ρ f z - ∑ w ∈ A.S, r w * f w := by
  rw [liftValue_shift]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hm]
  ring

end OnlineMetricMatching.PathAllocation
