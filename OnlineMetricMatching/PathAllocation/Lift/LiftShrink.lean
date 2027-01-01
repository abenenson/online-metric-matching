module

public import OnlineMetricMatching.PathAllocation.Lift.Lift

/-!
# Shrinking the live set

`lift_shrink` compares values after simultaneous deaths. A newly unextended
terminal can send its whole mass to any former extension. All base steps
are preserved, and rewards increase weakly when their flow increases.
-/

@[expose] public section
noncomputable section

open Finset Set
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

variable {V N O I : Type*} [Fintype V] [Fintype N] [Fintype O] [Fintype I]
  {T : LiftTree V N} {A B : LiftState V O I} {J : ℕ} {β δ ρ : ℝ}
  {f : V → ℝ} {z y : V → O → V → V → ℝ}

/-- Allowed endpoint rule. A leaf can include itself among its descendant
leaves. A terminal with no live leaf stops at itself. -/
def liftChoices (terms : Finset V) (below : V → V → Prop) (S : Finset V) (t d : V) :=
  t ∈ terms ∧ ((d ∈ S ∧ below t d) ∨ (d = t ∧ ¬∃ w ∈ S, below t w))

namespace LiftRoutes

variable {R : LiftRoutes V O I} {q : V → ℝ} {x u : O → V → V → ℝ}

/-- Change only the endpoint rule. Inactive paid indices stay in the array
with zero flow. -/
def restrictTo (R : LiftRoutes V O I) (P : V → V → Prop) := {R with allowed := P}

/-- Redistribute within each terminal without merging different offers. -/
private def send (m : V → V → V) (x : O → V → V → ℝ) (o : O) (t d : V) :=
  ∑ w ∈ univ with m t w = d, x o t w

omit [Fintype O] in
private lemma collapse_send (m : V → V → V) (x : O → V → V → ℝ) :
    collapse (send m x) = collapse x := by
  funext o t
  exact sum_fiberwise univ (m t) (x o t)

omit [Fintype O] in
private lemma routeFlow_send (m : V → V → V) (o : O) (s : Finset (V × V)) :
    routeFlow o s (send m x) =
    ∑ j : V × V, if (j.1, m j.1 j.2) ∈ s then x o j.1 j.2 else 0 := by
  let F (j : V × V) := if j ∈ s then send m x o j.1 j.2 else 0
  have e : routeFlow o s (send m x) = ∑ j, F j := by
    simp [routeFlow, F]
  rw [e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_fiberwise univ (m t) (fun w ↦ if (t, m t w) ∈ s then x o t w else 0)]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [F, send]
  split
  · rename_i h
    exact sum_congr rfl fun w hw ↦ by simp [(mem_filter.mp hw).2, h]
  · rename_i h
    exact (sum_eq_zero fun w hw ↦ by simp [(mem_filter.mp hw).2, h]).symm

omit [Fintype I] in
private lemma send_back {P : V → V → Prop} (hx : x ∈ (R.restrictTo P).Plans q)
    (keep : ∀ t d, P t d → ∃ w, R.allowed t w ∧
      ∀ i, (t,d) ∈ R.path i → (t,w) ∈ R.path i) :
    ∃ u ∈ R.Plans q, ∀ o i, routeFlow o (R.path i) x ≤ routeFlow o (R.path i) u := by
  have H (t d : V) : ∃ w, P t d → R.allowed t w ∧
      ∀ i, (t,d) ∈ R.path i → (t,w) ∈ R.path i := by
    by_cases hd : P t d
    · obtain ⟨w, hw⟩ := keep t d hd
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨d, fun h ↦ (hd h).elim⟩
  choose m hm using H
  refine ⟨send m x, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun o t d ↦ sum_nonneg fun w _ ↦ hx.nonneg o t w
  · intro o t d hd
    refine sum_eq_zero fun w hw ↦ hx.support o t w ?_
    exact fun h ↦ hd ((mem_filter.mp hw).2 ▸ (hm t w h).1)
  · rw [collapse_send]
    exact hx.feasible
  · intro o i
    rw [routeFlow_send]
    apply le_trans (b := ∑ j : V × V, if j ∈ R.path i then x o j.1 j.2 else 0)
    · simp [routeFlow]
    refine sum_le_sum fun ⟨t,d⟩ _ ↦ ?_
    by_cases hd : P t d
    · by_cases hi : (t,d) ∈ R.path i
      · simp [hi, (hm t d hd).2 i hi]
      · simp only [ite_eq_right hi]
        split
        · exact hx.nonneg _ _ _
        · exact le_rfl
    · simp [hx.support o t d hd]

/-- Restoring live leaves admits the restricted plan after redistributing
newly stopped amounts. The maximizer on the larger support does at least as well. -/
theorem reward_shrink {S S' dead : Finset V} {v : V} {below : V → V → Prop}
    (h : R.Valid v S dead J) (p : LiftBudget β δ ρ J) (hf : R.Fits f)
    (hs : S' ⊆ S) (old : R.allowed = liftChoices R.terminals below S)
    (base : ∀ i t d, (t,t) ∈ R.path i → (t,d) ∈ R.path i)
    (hx : x ∈ (R.restrictTo (liftChoices R.terminals below S')).Plans q)
    (hu : R.Best δ q f u) :
    R.reward δ f x ≤ R.reward δ f u := by
  have keep (t d : V) (hd : liftChoices R.terminals below S' t d) :
      ∃ w, R.allowed t w ∧ ∀ i, (t,d) ∈ R.path i → (t,w) ∈ R.path i := by
    rw [old]
    rcases hd with ⟨ht, ⟨hd, hb⟩ | ⟨eq, _⟩⟩
    · exact ⟨d, ⟨ht, .inl ⟨hs hd, hb⟩⟩, fun _ ↦ id⟩
    · subst d
      by_cases he : ∃ w ∈ S, below t w
      · obtain ⟨w, hw, hb⟩ := he
        exact ⟨w, ⟨ht, .inl ⟨hw, hb⟩⟩, fun i ↦ base i t w⟩
      · exact ⟨t, ⟨ht, .inr ⟨rfl, he⟩⟩, fun _ ↦ id⟩
  obtain ⟨a, ha, hle⟩ := send_back hx keep
  apply le_trans _ (hu.2 ha)
  unfold reward routeReward
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_pos (liftCoeff_pos p.delta p.lt_one _) (h.pos i.2)).le
  exact (strictMonoOn_offerReward p.delta p.lt_one.le (hf i.2) _).monotoneOn
    (hx.routeFlow_mem _ _ (h.cap_le _)) (ha.routeFlow_mem _ _ (h.cap_le _)) (hle _ _)

end LiftRoutes

/-- Two support states of the same tree. Old steps unused after shrinkage
remain in the array. A route stopping at the terminal is the base portion
of every extension from that terminal. -/
structure LiftRestriction (T : LiftTree V N) (A B : LiftState V O I)
    (below : V → V → Prop) : Prop where
  subset : B.S ⊆ A.S
  count : A.count ≤ B.count
  old : ∀ v ∈ T.edges, (A.routes v).allowed = liftChoices (A.routes v).terminals below A.S
  new : ∀ v ∈ T.edges, B.routes v =
    (A.routes v).restrictTo (liftChoices (A.routes v).terminals below B.S)
  base : ∀ v ∈ T.edges, ∀ i t d,
    (t,t) ∈ (A.routes v).path i → (t,d) ∈ (A.routes v).path i

omit [Fintype V] in
/-- Computing dead ancestor counts from the same ancestor sets supplies
the count ordering in `LiftRestriction`. -/
theorem lift_count_mono {S S' : Finset V} (hs : S' ⊆ S) (anc : V → Finset V)
    (below : V → V → Prop) (v : V) :
    ((anc v).filter fun u ↦ ¬∃ w ∈ S, below u w).card ≤
      ((anc v).filter fun u ↦ ¬∃ w ∈ S', below u w).card := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨ha, hd⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨ha, fun ⟨w, hw, h⟩ ↦ hd ⟨w, hs hw, h⟩⟩

private lemma term_mono (h : T.Valid) (hb : 0 < β) (hf : PriceLip T.dist f)
    {v : V} (hv : v ∈ T.edges) {l l' : ℝ} (hl : l' ≤ l) :
    T.term β l' f v ≤ T.term β l f v := by
  have nn : 0 ≤ (∑ i, tailValue β (T.tail v i, T.slope f v)) + T.mean v := by
    rw [LiftTree.mean_edge hv, ← sum_add_distrib]
    refine sum_nonneg fun i _ ↦ ?_
    have hp := h.prob v hv i
    have ht := h.slope hf hv
    linarith [price_le_tailValue hb hp ht, mul_le_mul_of_nonneg_right ht.1 hp.1]
  unfold LiftTree.term
  linear_combination mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (h.pos v hv).le) nn

/-- Shrinking live support, including simultaneous terminal deaths, weakly
lowers the value. Even a nonmaximal plan on the smaller support is covered. -/
theorem lift_shrink (h : LiftData T A J) (p : LiftBudget β δ ρ J)
    (hf : PriceLip T.dist f) {below : V → V → Prop} (r : LiftRestriction T A B below)
    (hz : LiftBest T A δ f z) (hy : ∀ v ∈ T.edges, y v ∈ (B.routes v).Plans T.mean) :
    liftValue T B β δ ρ f y ≤ liftValue T A β δ ρ f z := by
  unfold liftValue
  refine add_le_add le_rfl (sum_le_sum fun v hv ↦ ?_)
  have hd := pow_le_pow_of_le_one p.rho.le p.unit (r.count v)
  refine add_le_add (term_mono h.tree p.beta hf hv hd) ?_
  have ha := h.routes v hv
  have hp := h.fits hf hv
  have hx := hy v hv
  rw [r.new v hv] at hx ⊢
  have hr := LiftRoutes.reward_shrink ha p hp r.subset (r.old v hv) (r.base v hv) hx
    (hz v hv)
  have hn : 0 ≤ (A.routes v).reward δ f (z v) := by
    unfold LiftRoutes.reward routeReward
    exact sum_nonneg fun i _ ↦ mul_nonneg
      (mul_pos (liftCoeff_pos p.delta p.lt_one _) (ha.pos i.2)).le
      (offerReward_nonneg p.delta p.lt_one.le
        ((hz v hv).1.routeFlow_mem _ _ (ha.cap_le _)) (hp _))
  have hk := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) p.beta.le
  exact (mul_le_mul_of_nonneg_left hr (mul_nonneg hk (pow_nonneg p.rho.le _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hk) hn)

end OnlineMetricMatching.PathAllocation
