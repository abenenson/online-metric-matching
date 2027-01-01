module

public import OnlineMetricMatching.PathAllocation.Lift.AllocationOptimization

/-!
# Maximal allocations cover half of any feasible total

`half_of_noSlack` charges the comparator to saturated offers and terminals.
`noSlack_of_isMaxOn` applies to any increasing objective. The route version allows
a terminal amount to be split among several permitted extensions.
-/

@[expose] public section
noncomputable section

open Set Finset

namespace OnlineMetricMatching.PathAllocation

variable {O T : Type*} [Fintype O] [Fintype T]

/-- Total mass assigned to eligible pairs. -/
def allocated (x : O → T → ℝ) : ℝ := ∑ o, ∑ t, x o t

/-- A nonnegative matrix supported on the eligibility graph, with both sets of caps. -/
structure Feasible (edge : O → T → Prop) (s : O → ℝ) (q : T → ℝ)
    (x : O → T → ℝ) : Prop where
  nonneg : ∀ o t, 0 ≤ x o t
  support : ∀ o t, ¬edge o t → x o t = 0
  offer : ∀ o, ∑ t, x o t ≤ s o
  terminal : ∀ t, ∑ o, x o t ≤ q t

/-- Every eligible pair has a saturated endpoint. -/
def NoSlack (edge : O → T → Prop) (s : O → ℝ) (q : T → ℝ) (x : O → T → ℝ) : Prop :=
  ∀ o t, edge o t → (∑ j, x o j) = s o ∨ (∑ i, x i t) = q t

variable {edge : O → T → Prop} {s : O → ℝ} {q : T → ℝ} {x y : O → T → ℝ}

/-- Split the comparison by saturated offer. Remaining positive entries occur
only in saturated columns. This charges each side at most once. -/
theorem allocated_le_twice (hx : Feasible edge s q x) (hn : NoSlack edge s q x)
    (hy : Feasible edge s q y) : allocated y ≤ 2 * allocated x := by
  classical
  let sat (o : O) := (∑ j, x o j) = s o
  let a (o : O) (t : T) := if sat o then y o t else 0
  let b (o : O) (t : T) := if sat o then 0 else y o t
  have ha : allocated a ≤ allocated x := by
    apply sum_le_sum
    intro o _
    by_cases h : sat o
    · simpa [a,h] using (hy.offer o).trans_eq (Eq.symm h)
    simpa [a,h] using sum_nonneg (s := univ) (fun t _ ↦ hx.nonneg o t)
  have hb : allocated b ≤ allocated x := by
    unfold allocated
    rw [sum_comm, sum_comm (f := x)]
    apply sum_le_sum
    intro t _
    by_cases ht : (∑ i, x i t) = q t
    · rw [ht]
      apply le_trans _ (hy.terminal t)
      apply sum_le_sum
      intro o _
      unfold b
      split
      · exact hy.nonneg o t
      exact le_rfl
    apply sum_le_sum
    intro o _
    by_cases he : edge o t
    · have ho : sat o := (hn o t he).resolve_right ht
      simpa [b,ho] using hx.nonneg o t
    simpa [b,hy.support o t he] using hx.nonneg o t
  have he : allocated y = allocated a + allocated b := by
    unfold allocated
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro o _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : sat o <;> simp [a,b,h]
  rw [he, two_mul]
  exact add_le_add ha hb

/-- Coverage need only give a feasible lower bound, with no optimality assumption. -/
theorem half_of_noSlack {V : ℝ} (hx : Feasible edge s q x) (hn : NoSlack edge s q x)
    (cover : ∃ y, Feasible edge s q y ∧ V ≤ allocated y) :
    V / 2 ≤ allocated x := by
  obtain ⟨y,hy,h⟩ := cover
  linarith only [h, allocated_le_twice hx hn hy]

private def bump [DecidableEq O] [DecidableEq T] (x : O → T → ℝ)
    (o : O) (t : T) (d : ℝ) (i : O) (j : T) :=
  x i j + if i = o then (if j = t then d else 0) else 0

private lemma feasible_bump [DecidableEq O] [DecidableEq T] (hx : Feasible edge s q x)
    {o : O} {t : T} (he : edge o t) {d : ℝ} (hd : 0 < d)
    (ho : d ≤ s o - ∑ j, x o j) (ht : d ≤ q t - ∑ i, x i t) :
    Feasible edge s q (bump x o t d) ∧ x < bump x o t d := by
  have hle : x ≤ bump x o t d := by
    intro i j
    unfold bump
    split_ifs <;> linarith
  refine ⟨⟨fun i j ↦ (hx.nonneg i j).trans (hle i j), ?_, ?_, ?_⟩,
    hle, fun h ↦ ?_⟩
  · intro i j hij
    unfold bump
    rw [hx.support i j hij]
    split_ifs <;> simp_all
  · intro i
    by_cases hi : i = o
    · subst i
      simpa [bump, sum_add_distrib] using (le_sub_iff_add_le'.mp ho)
    simpa [bump, hi] using hx.offer i
  · intro j
    by_cases hj : j = t
    · subst j
      simpa [bump, sum_add_distrib] using (le_sub_iff_add_le'.mp ht)
    simpa [bump, hj] using hx.terminal j
  · exact hd.not_ge (by simpa [bump] using h o t)

/-- A feasible matrix maximal under pointwise increases has no slack pair. -/
theorem noSlack_of_maximal (hx : Feasible edge s q x)
    (hm : ∀ y, Feasible edge s q y → ¬x < y) : NoSlack edge s q x := by
  classical
  intro o t he
  by_contra! hs
  have ho := sub_pos.mpr ((hx.offer o).lt_of_ne hs.1)
  have ht := sub_pos.mpr ((hx.terminal t).lt_of_ne hs.2)
  obtain ⟨hy,hxy⟩ := feasible_bump hx he (lt_min ho ht) (min_le_left _ _) (min_le_right _ _)
  exact hm _ hy hxy

/-- Strict increase for comparable feasible matrices suffices. -/
theorem noSlack_of_isMaxOn {f : (O → T → ℝ) → ℝ} (hx : Feasible edge s q x)
    (hi : StrictMonoOn f {z | Feasible edge s q z})
    (hm : IsMaxOn f {z | Feasible edge s q z} x) : NoSlack edge s q x :=
  noSlack_of_maximal hx fun y hy hxy ↦ (hi hx hy hxy).not_ge (isMaxOn_iff.mp hm y hy)

section Routes

variable {D I : Type*} [Fintype D] [Fintype I]

/-- Combine the extension choices at each terminal. A terminal without extension
can use a single dummy choice. -/
def collapse (z : O → T → D → ℝ) (o : O) (t : T) : ℝ := ∑ d, z o t d

/-- An allocation with an explicit distribution of each amount over its allowed
extensions. There are no extra capacity constraints on these choices. -/
structure Routed (edge : O → T → Prop) (s : O → ℝ) (q : T → ℝ)
    (allowed : O → T → D → Prop) (z : O → T → D → ℝ) : Prop where
  nonneg : ∀ o t d, 0 ≤ z o t d
  support : ∀ o t d, ¬allowed o t d → z o t d = 0
  feasible : Feasible edge s q (collapse z)

variable {allowed : O → T → D → Prop} {z : O → T → D → ℝ}

/-- Any feasible increase of the underlying matrix lifts to an increase of
the extended matrix. Send each increment along one permitted extension. -/
theorem Routed.lift (hz : Routed edge s q allowed z)
    (ha : ∀ o t, edge o t → ∃ d, allowed o t d)
    (hy : Feasible edge s q y) (hlt : collapse z < y) :
    ∃ z', Routed edge s q allowed z' ∧ z < z' ∧ collapse z' = y := by
  classical
  let extra (o : O) (t : T) (d : D) :=
    if h : edge o t then
      if d = (ha o t h).choose then y o t - collapse z o t else 0
    else 0
  let z' (o : O) (t : T) (d : D) := z o t d + extra o t d
  have hle : z ≤ z' := by
    intro o t d
    apply le_add_of_nonneg_right
    unfold extra
    split_ifs
    · exact sub_nonneg.mpr (hlt.le o t)
    all_goals exact le_rfl
  have he : collapse z' = y := by
    funext o t
    change ∑ d, (z o t d + extra o t d) = y o t
    rw [sum_add_distrib]
    change collapse z o t + _ = _
    by_cases h : edge o t
    · simp [extra,h]
    simp [extra,h,hz.feasible.support o t h,hy.support o t h]
  refine ⟨z', ⟨fun o t d ↦ (hz.nonneg o t d).trans (hle o t d), ?_, he.symm ▸ hy⟩,
    ⟨hle, ?_⟩, he⟩
  · intro o t d h
    unfold z' extra
    rw [hz.support o t d h]
    split_ifs with ho hd
    · exact (h (hd.symm ▸ (ha o t ho).choose_spec)).elim
    all_goals simp
  · intro h
    exact hlt.ne ((congrArg collapse (le_antisymm hle h)).trans he)

/-- A maximum over extended allocations already saturates an endpoint of each
eligible pair before extension. -/
theorem noSlack_of_routedMax {f : (O → T → D → ℝ) → ℝ}
    (hz : Routed edge s q allowed z) (ha : ∀ o t, edge o t → ∃ d, allowed o t d)
    (hi : StrictMonoOn f {u | Routed edge s q allowed u})
    (hm : IsMaxOn f {u | Routed edge s q allowed u} z) :
    NoSlack edge s q (collapse z) := by
  apply noSlack_of_maximal hz.feasible
  intro y hy hlt
  obtain ⟨u,hu,hzu,_⟩ := hz.lift ha hy hlt
  exact (hi hz hu hzu).not_ge (isMaxOn_iff.mp hm u hu)

/-- Flow on one paid edge of one offer, given the choices routed along it. -/
def routeFlow (o : O) (path : Finset (T × D)) (u : O → T → D → ℝ) :=
  ∑ j ∈ path, u o j.1 j.2

theorem Routed.routeFlow_mem (hz : Routed edge s q allowed z)
    (o : O) (path : Finset (T × D)) {ω : ℝ} (hs : s o ≤ 2 * ω) :
    routeFlow o path z ∈ Icc 0 (2 * ω) := by
  refine ⟨sum_nonneg fun j _ ↦ hz.nonneg o j.1 j.2, ?_⟩
  unfold routeFlow
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ path)
    (fun j _ _ ↦ hz.nonneg o j.1 j.2)).trans
  rw [Fintype.sum_prod_type]
  exact (hz.feasible.offer o).trans hs

/-- The fixed-price reward. Each index names a paid edge of a specified offer. -/
def routeReward (δ : ℝ) (ω : O → ℝ) (owner : I → O) (path : I → Finset (T × D))
    (w price : I → ℝ) (u : O → T → D → ℝ) : ℝ :=
  ∑ i, w i * offerReward δ (ω (owner i)) (routeFlow (owner i) (path i) u, price i)

variable {δ : ℝ} {ω : O → ℝ} {owner : I → O} {path : I → Finset (T × D)}
    {w price : I → ℝ}

/-- Every allowed choice must traverse some paid edge, for example the first
edge of its offer. Other edges may collect arbitrary subsets of the choices. -/
theorem strictMonoOn_routeReward (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ o, s o ≤ 2 * ω o) (hw : ∀ i, 0 < w i) (hp : ∀ i, price i ∈ priceRange)
    (paid : ∀ o t d, allowed o t d → ∃ i, owner i = o ∧ (t,d) ∈ path i) :
    StrictMonoOn (routeReward δ ω owner path w price) {u | Routed edge s q allowed u} := by
  intro u hu v hv h
  change Routed edge s q allowed u at hu
  change Routed edge s q allowed v at hv
  have hi (i : I) := strictMonoOn_offerReward hd hd' (hp i) (ω (owner i))
  have hr (i : I) := hu.routeFlow_mem (owner i) (path i) (hs _)
  have hr' (i : I) := hv.routeFlow_mem (owner i) (path i) (hs _)
  have hm (i : I) (j : T × D) (_ : j ∈ path i) :=
    h.le (owner i) j.1 j.2
  apply sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left
      ((hi i).monotoneOn (hr i) (hr' i) (sum_le_sum (hm i))) (hw i).le
  · have hex : ∃ o t d, u o t d < v o t d := by
      by_contra! hn
      exact h.not_ge (fun o t d ↦ hn o t d)
    obtain ⟨o,t,d,hlt⟩ := hex
    have ha : allowed o t d := by
      by_contra hn
      exact hlt.not_ge ((hv.support o t d hn).le.trans (hu.nonneg o t d))
    obtain ⟨i,ho,hj⟩ := paid o t d ha
    refine ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((hi i) (hr i) (hr' i) ?_) (hw i)⟩
    exact sum_lt_sum (hm i) ⟨(t,d),hj,by simpa [ho] using hlt⟩

/-- The optimizing flow supplies at least half of the coverage bound, including
when live terminals require a further distribution to leaves. -/
theorem half_of_routeReward_max {V : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ o, s o ≤ 2 * ω o) (hw : ∀ i, 0 < w i) (hp : ∀ i, price i ∈ priceRange)
    (ha : ∀ o t, edge o t → ∃ d, allowed o t d)
    (paid : ∀ o t d, allowed o t d → ∃ i, owner i = o ∧ (t,d) ∈ path i)
    (hz : Routed edge s q allowed z)
    (hm : IsMaxOn (routeReward δ ω owner path w price) {u | Routed edge s q allowed u} z)
    (cover : ∃ y, Feasible edge s q y ∧ V ≤ allocated y) :
    V / 2 ≤ allocated (collapse z) :=
  half_of_noSlack hz.feasible (noSlack_of_routedMax hz ha
    (strictMonoOn_routeReward hd hd' hs hw hp paid) hm) cover

/-- At fixed data the extension polytope is compact. Each component is bounded
by its offer cap, even when the permitted choices depend on the pair. -/
theorem isCompact_routed :
    IsCompact {u | Routed edge s q allowed u} := by
  apply (isCompact_Icc (a := (0 : O → T → D → ℝ)) (b := fun o _ _ ↦ s o)).of_isClosed_subset
  · apply isClosed_of_closure_subset
    intro u hu
    have keep {p : (O → T → D → ℝ) → Prop} (hc : IsClosed {v | p v})
        (h : ∀ v, Routed edge s q allowed v → p v) : p u :=
      closure_minimal (fun v hv ↦ h v hv) hc hu
    have hn (o : O) (t : T) (d : D) : 0 ≤ u o t d :=
      keep (p := fun v ↦ 0 ≤ v o t d) (isClosed_le continuous_const (by fun_prop))
        fun _ hv ↦ hv.nonneg o t d
    refine ⟨hn, ?_, ⟨fun o t ↦ sum_nonneg fun d _ ↦ hn o t d, ?_, ?_, ?_⟩⟩
    · intro o t d h
      exact keep (p := fun v ↦ v o t d = 0) (isClosed_eq (by fun_prop) continuous_const)
        fun _ hv ↦ hv.support o t d h
    · intro o t h
      exact keep (p := fun v ↦ collapse v o t = 0)
        (isClosed_eq (by unfold collapse; fun_prop) continuous_const)
        fun _ hv ↦ hv.feasible.support o t h
    · intro o
      exact keep (p := fun v ↦ ∑ t, collapse v o t ≤ s o)
        (isClosed_le (by unfold collapse; fun_prop) continuous_const)
        fun _ hv ↦ hv.feasible.offer o
    · intro t
      exact keep (p := fun v ↦ ∑ o, collapse v o t ≤ q t)
        (isClosed_le (by unfold collapse; fun_prop) continuous_const)
        fun _ hv ↦ hv.feasible.terminal t
  intro u hu
  change Routed edge s q allowed u at hu
  refine ⟨hu.nonneg, ?_⟩
  intro o t d
  have h₁ : u o t d ≤ collapse u o t :=
    single_le_sum (fun j _ ↦ hu.nonneg o t j) (mem_univ d)
  have h₂ : collapse u o t ≤ ∑ j, collapse u o j :=
    single_le_sum (fun j _ ↦ hu.feasible.nonneg o j) (mem_univ t)
  exact h₁.trans (h₂.trans (hu.feasible.offer o))

omit [Fintype O] [Fintype T] [Fintype D] in
theorem continuous_routeReward (δ : ℝ) (ω : O → ℝ) (owner : I → O)
    (path : I → Finset (T × D)) (w price : I → ℝ) :
    Continuous (routeReward δ ω owner path w price) := by
  unfold routeReward
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_offerReward δ (ω (owner i))).comp
    (show Continuous (fun u ↦ (routeFlow (owner i) (path i) u, price i)) by
      unfold routeFlow
      fun_prop))

/-- A comparison flow implies nonnegative caps. Hence zero is available, and
there is an actual maximizer of the extended fixed-price reward. -/
theorem exists_routeReward_max (hy : Feasible edge s q y)
    (allowed : O → T → D → Prop) (δ : ℝ) (ω : O → ℝ) (owner : I → O)
    (path : I → Finset (T × D)) (w price : I → ℝ) :
    ∃ z, Routed edge s q allowed z ∧
      IsMaxOn (routeReward δ ω owner path w price) {u | Routed edge s q allowed u} z := by
  have h₀ : Routed edge s q allowed 0 := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [collapse]
    · simp [collapse]
    · intro o
      simpa [collapse] using
        (sum_nonneg (fun t _ ↦ hy.nonneg o t)).trans (hy.offer o)
    · intro t
      simpa [collapse] using
        (sum_nonneg (fun o _ ↦ hy.nonneg o t)).trans (hy.terminal t)
  exact isCompact_routed.exists_isMaxOn ⟨0,h₀⟩
    (continuous_routeReward δ ω owner path w price).continuousOn

end Routes

end OnlineMetricMatching.PathAllocation
