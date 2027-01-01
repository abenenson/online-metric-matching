module

public import OnlineMetricMatching.PathAllocation.Statement
public import OnlineMetricMatching.DistanceReduction.Rescaling

/-!
# From full positive inputs on integer metrics to all histories

`localRule` serves locally until the first surplus, then follows the original
rule through the resulting permutation. `competitive_of_full` pads prefixes in
the analysis. `matchingBound_of_integer` combines this with rounding and the
distance reduction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {n k : ℕ} {R : ℝ}

/-- One lottery on all histories. Its guarantee is needed only at full length
on fixed inputs with positive optimum. -/
def FullPositive (v : S → X) (p : Algorithm X S) (R : ℝ) : Prop :=
  ∀ x : Fin (Fintype.card S) → X, 0 < opt v x → expected v p x le_rfl ≤ R * opt v x

/-- The global bound on copies stays fixed even for smaller components. -/
def IntegerNormalized (k : ℕ) (R : ℝ) : Prop :=
  ∀ (X S : Type) [MetricSpace X] [Finite X] [Fintype S] (v : S → X),
    Surjective v → Fintype.card S ≤ k →
    (∀ x y : X, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2 ∧
      ∃ m : ℕ, dist x y = m) →
    ∃ p : Algorithm X S, FullPositive v p R

section LocalService
variable [DecidableEq S] (v : S → X)

/-- A zero-cost prefix can be extended locally whenever the longer optimum
is zero. Translate its optimal assignment to the actual prefix by a switch
of zero potential, so even coincident copies retain distinct labels. -/
lemma LocalService.available (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S)
    (a : Fin n → S) (e : Equiv.Perm S) (ha : Injective a)
    (hc : cost v x (e ∘ a) = 0) (hz : opt v (push y x) = 0) :
    ∃ j ∈ free a, y = v (e j) := by
  obtain ⟨b, hb, he, _⟩ := exists_optimal v (push y x) h
  obtain ⟨i, b, rfl⟩ := Fin.exists_cons b
  obtain ⟨hi, hb⟩ := inj_push.mp hb
  obtain ⟨f, hf, _, hp⟩ := switch v x b (e ∘ a) hb (e.injective.comp ha)
  refine ⟨e.symm (f i), mem_free.mpr ?_, ?_⟩
  · intro hu
    obtain ⟨r, hr⟩ := mem_used.mp hu
    have ht : f (b r) = f i := by rw [hf, comp_apply, hr, e.apply_symm_apply]
    exact hi (mem_used.mpr ⟨r, f.injective ht⟩)
  · rw [e.apply_symm_apply, ← dist_eq_zero]
    have hd : dist (v i) (v (f i)) ≤ potential v b f :=
      single_le_sum (f := fun s ↦ dist (v s) (v (f s)))
        (fun _ _ ↦ dist_nonneg) (mem_free.mpr hi)
    rw [cost_push, hz] at he
    exact le_antisymm (by linarith [dist_triangle y (v i) (v (f i))]) dist_nonneg

/-- During local service exchange partners before consuming the new copy.
At the first positive optimum and thereafter keep the bijection fixed. -/
def update (x : Fin n → X) (y : X) (a : Fin n → S)
    (i : S) (e : Equiv.Perm S) : Equiv.Perm S :=
  if h : opt v (push y x) = 0 ∧ ∃ j ∈ free a, y = v (e j) then
    (Equiv.swap i h.2.choose).trans e
  else e

private lemma update_spec (x : Fin n → X) (y : X) (a : Fin n → S)
    (i : S) (e : Equiv.Perm S) (hi : i ∉ used a) :
    let f := update v x y a i e
    (∀ r, f (a r) = e (a r)) ∧
    dist y (v (f i)) + potential v (push i a) f ≤ dist y (v i) + potential v a e ∧
    (opt v (push y x) = 0 → (∃ j ∈ free a, y = v (e j)) → y = v (f i)) := by
  dsimp only [update]
  split
  · rename_i h
    obtain ⟨hj, hy⟩ := h.2.choose_spec
    refine ⟨fun r ↦ ?_, ?_, fun _ _ ↦ ?_⟩
    · have h₁ : a r ≠ i := fun t ↦ hi (mem_used.mpr ⟨r, t⟩)
      have h₂ : a r ≠ h.2.choose := fun t ↦ mem_free.mp hj (mem_used.mpr ⟨r, t⟩)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, ← hy, dist_self, zero_add,
        dist_comm, add_comm (dist (v i) y)]
      simpa only [← hy] using splice v a e hi h.2.choose
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, ← hy]
  · rename_i h
    refine ⟨fun _ ↦ rfl, ?_, fun hz hj ↦ (h ⟨hz, hj⟩).elim⟩
    linarith [potential_push v a e hi, dist_triangle y (v i) (v (e i))]

variable (p : Rule X S)

/-- Pair virtual labels with physical labels after each prefix. -/
def partners : {n : ℕ} → (Fin n → X) → n ≤ Fintype.card S → Equiv.Perm S
  | 0, _, _ => Equiv.refl S
  | _ + 1, z, h =>
    update v (Fin.tail z) (z 0) (p.run (Fin.tail z) (Nat.le_of_succ_le h))
      (p.run z h 0) (partners (Fin.tail z) (Nat.le_of_succ_le h))

private lemma partners_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    partners v p (push y x) h =
      update v x y (p.run x (Nat.le_of_succ_le h)) (p.run (push y x) h 0)
        (partners v p x (Nat.le_of_succ_le h)) := by
  rw [partners]
  simp [push]

/-- Starting with the first surplus, all subsequent arrivals use the same
bijection, since the optimum is nondecreasing on extensions. -/
theorem partners_of_positive (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S)
    (hz : 0 < opt v (push y x)) :
    partners v p (push y x) h = partners v p x (Nat.le_of_succ_le h) := by
  rw [partners_push, update, dite_eq_right (fun he ↦ hz.ne' he.1)]

omit [MetricSpace X] [DecidableEq S] in
lemma LocalService.run_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.run (push y x) h = push (p.run (push y x) h 0) (p.run x (Nat.le_of_succ_le h)) := by
  conv_rhs => rw [← p.past x y h, push, Fin.cons_self_tail]

omit [MetricSpace X] in
lemma LocalService.fresh (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.run (push y x) h 0 ∉ used (p.run x (Nat.le_of_succ_le h)) :=
  (inj_push.mp ((LocalService.run_push p x y h) ▸ p.legal (push y x) h)).1

/-- Simulate the rule on the same input. Its live labels are translated to
real copies by a permutation which also records every past assignment. -/
def localRule : Rule X S where
  run x h := partners v p x h ∘ p.run x h
  legal x h := (partners v p x h).injective.comp (p.legal x h)
  past x y h := by
    funext r
    rw [partners_push]
    change update v x y (p.run x _) (p.run (push y x) h 0) (partners v p x _)
      (Fin.tail (p.run (push y x) h) r) = _
    rw [p.past]
    exact (update_spec v x y _ _ (partners v p x _) (LocalService.fresh p x y h)).1 r

private lemma local_invariant (x : Fin n → X) (h : n ≤ Fintype.card S) :
    cost v x ((localRule v p).run x h) + potential v (p.run x h) (partners v p x h) ≤
      cost v x (p.run x h) ∧
    (opt v x = 0 → cost v x ((localRule v p).run x h) = 0) := by
  induction x using Fin.consInduction with
  | elim0 => simp [cost, partners, potential]
  | cons y x ih =>
    have ht := Nat.le_of_succ_le h
    obtain ⟨hc, hz⟩ := ih ht
    have hs := update_spec v x y _ _ (partners v p x ht) (LocalService.fresh p x y h)
    rw [tail_cost, (localRule v p).past]
    have head : (localRule v p).run (push y x) h 0 =
        partners v p (push y x) h (p.run (push y x) h 0) := rfl
    rw [head, partners_push]
    constructor
    · rw [tail_cost, p.past]
      conv_lhs =>
        rhs
        rw [LocalService.run_push p x y h]
      linarith! [hs.2.1]
    · intro he
      have h0 := hz (le_antisymm ((opt_mono x y h).trans he.le) (opt_nonneg ht))
      have hy := hs.2.2 he (LocalService.available v x y h _ _ (p.legal x ht) h0 he)
      rw [← hy, dist_self, h0, add_zero]

/-- Changing to local service before the first surplus costs nothing extra,
even on a prefix, for each deterministic draw. -/
theorem localRule_cost_le (x : Fin n → X) (h : n ≤ Fintype.card S) :
    cost v x ((localRule v p).run x h) ≤ cost v x (p.run x h) :=
  (le_add_of_nonneg_right (potential_nonneg v _ _)).trans (local_invariant v p x h).1

/-- Every draw has zero cost on every zero-optimum history. -/
theorem localRule_cost_zero (x : Fin n → X) (h : n ≤ Fintype.card S) (hz : opt v x = 0) :
    cost v x ((localRule v p).run x h) = 0 :=
  (local_invariant v p x h).2 hz

end LocalService

variable {v : S → X} {p : Algorithm X S}

/-- Pad by one request at an unused copy of an optimal assignment.
The padding depends only on the input, never on the lottery draw. -/
theorem pad_one (v : S → X) (x : Fin n → X) (h : n < Fintype.card S) :
    ∃ i : S, opt v (push (v i) x) = opt v x := by
  obtain ⟨a, ha, he, _⟩ := exists_optimal v x h.le
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (used a).card < (univ : Finset S).card by rwa [used_card ha, card_univ])
  refine ⟨i, le_antisymm ?_ (opt_mono x _ h)⟩
  apply (opt_le (inj_push.mpr ⟨hi, ha⟩)).trans
  rw [cost_push, dist_self, zero_add, he]

/-- A full-length estimate for the positive inputs suffices on every
positive prefix, with the very same lottery. -/
theorem FullPositive.prefix (hp : FullPositive v p R) (x : Fin n → X)
    (h : n ≤ Fintype.card S) (hx : 0 < opt v x) : expected v p x h ≤ R * opt v x := by
  induction h using Nat.decreasingInduction with
  | self => exact hp x hx
  | of_succ n hn ih =>
    obtain ⟨i, hi⟩ := pad_one v x hn
    have ht := ih (push (v i) x) (by rwa [hi])
    rw [hi] at ht
    apply le_trans _ ht
    apply p.mono
    intro r
    rw [tail_cost, r.past]
    exact le_add_of_nonneg_left dist_nonneg

/-- A repair that never increases cost and serves zero-optimum histories for
free extends a full positive bound to all histories. -/
theorem FullPositive.competitive_map (hp : FullPositive v p R) (repair : Rule X S → Rule X S)
    (le : ∀ r {n : ℕ} (x : Fin n → X) h, cost v x ((repair r).run x h) ≤ cost v x (r.run x h))
    (zero : ∀ r {n : ℕ} (x : Fin n → X) h, opt v x = 0 → cost v x ((repair r).run x h) = 0) :
    Competitive v (p.map repair) R := by
  intro n x h
  change p.mean (fun r ↦ cost v x ((repair r).run x h)) ≤ _
  rcases (opt_nonneg (v := v) (x := x) h).eq_or_lt with hz | hx
  · simp only [zero _ x h hz.symm, ← hz, mul_zero, p.const, le_refl]
  · exact (p.mono fun r ↦ le r x h).trans (hp.prefix x h hx)

/-- Removing both the positive-optimum and full-length restrictions
preserves the ratio. -/
theorem competitive_of_full (hp : FullPositive v p R) :
    Competitive v (p.map (localRule v)) R :=
  hp.competitive_map (localRule v) (fun r {_} x h ↦ localRule_cost_le v r x h)
    (fun r {_} x h ↦ localRule_cost_zero v r x h)

/-! ## Capping and rounding

The library rounds the upper endpoint to a power of two. Capping it back at
the square of the number of copies loses at most two in one direction, and
rounding up loses at most two in the other.
-/

private lemma dyadic_le (hk : 1 ≤ k) : (2 : ℝ) ^ levels k ≤ 2 * (k : ℝ) ^ 2 := by
  suffices 2 ^ levels k ≤ 2 * k ^ 2 by exact_mod_cast this
  rcases hk.eq_or_lt with he | ht
  · subst k
    simp [levels]
  have hx : 1 < k ^ 2 := one_lt_pow₀ ht (by decide)
  have hp := Nat.clog_pos (by decide : 1 < 2) hx
  unfold levels
  calc
    _ = 2 * 2 ^ (Nat.clog 2 (k ^ 2)).pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hp]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 hx).le

/-- The integer metric on the same points. The positive cap preserves separation. -/
@[instance_reducible]
def rounded (X : Type) [MetricSpace X] (hk : 1 ≤ k) : MetricSpace X where
  dist x y := ⌈min (dist x y) ((k : ℝ) ^ 2)⌉₊
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    have ht : min (dist x z) ((k : ℝ) ^ 2) ≤
        min (dist x y) ((k : ℝ) ^ 2) + min (dist y z) ((k : ℝ) ^ 2) := by
      rcases le_total (dist x y) ((k : ℝ) ^ 2) with h | h
      · rw [min_eq_left h]
        rcases le_total (dist y z) ((k : ℝ) ^ 2) with g | g
        · rw [min_eq_left g]
          exact (min_le_left _ _).trans (dist_triangle x y z)
        · rw [min_eq_right g]
          exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right
          (le_min dist_nonneg (sq_nonneg _)))
    exact_mod_cast (Nat.ceil_mono ht).trans (Nat.ceil_add_le _ _)
  eq_of_dist_eq_zero := by
    intro x y he
    by_contra hn
    have hd := dist_pos.mpr hn
    have hp : 0 < min (dist x y) ((k : ℝ) ^ 2) := lt_min hd (by positivity)
    exact (hp.trans_le (Nat.le_ceil _)).ne' he

private lemma round_bounds (hk : 1 ≤ k) {d : ℝ} (hd : 1 ≤ d)
    (hu : d ≤ 2 ^ levels k) :
    let m : ℝ := ⌈min d ((k : ℝ) ^ 2)⌉₊
    1 ≤ m ∧ m ≤ (k : ℝ) ^ 2 ∧ d ≤ 2 * m ∧ m ≤ 2 * d := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := le_min hd (one_le_pow₀ (n := 2) hk')
  have hm := Nat.le_ceil (min d ((k : ℝ) ^ 2))
  refine ⟨h.trans hm, ?_, ?_, ?_⟩
  · have hc : ⌈min d ((k : ℝ) ^ 2)⌉₊ ≤ k ^ 2 := by
      rw [Nat.ceil_le, Nat.cast_pow]
      exact min_le_right _ _
    exact_mod_cast hc
  · apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
    rcases min_choice d ((k : ℝ) ^ 2) with he | he
    · rw [he]
      linarith
    · rw [he]
      exact hu.trans (dyadic_le hk)
  · apply (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans
    linarith [min_le_left d ((k : ℝ) ^ 2)]

/-- Transfer a rounded guarantee to the same lottery. The reverse distortion
depends on whether the diameter cap can be active. -/
theorem competitive_of_rounded (hk : 1 ≤ k) {A : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (edge_bound : ∀ x y : X, x ≠ y →
      let d := dist x y
      let m : ℝ := ⌈min d ((k : ℝ)^2)⌉₊
      d ≤ A * m ∧ m ≤ 2 * d)
    (hp : @Competitive X S (rounded X hk) _ v p R) : Competitive v p (A * 2 * R) := by
  intro n x hn
  have hc (a : Fin n → S) :
      cost v x a ≤ A * @cost X S n (rounded X hk) v x a ∧
      @cost X S n (rounded X hk) v x a ≤ 2 * cost v x a := by
    have edge (i : Fin n) :
        let d := dist (x i) (v (a i))
        let m : ℝ := ⌈min d ((k : ℝ) ^ 2)⌉₊
        d ≤ A * m ∧ m ≤ 2 * d := by
      by_cases he : x i = v (a i)
      · simp [he]
      exact edge_bound _ _ he
    unfold cost
    rw [mul_sum, mul_sum]
    exact ⟨sum_le_sum fun i _ ↦ (edge i).1, sum_le_sum fun i _ ↦ (edge i).2⟩
  obtain ⟨a, ha, he, _⟩ := exists_optimal v x hn
  have ho : @opt X S n (rounded X hk) v x ≤ 2 * opt v x := by
    rw [← he]
    exact (@opt_le X S n (rounded X hk) v x a _ ha).trans (hc a).2
  calc
    _ ≤ p.mean (fun r ↦ A * @cost X S n (rounded X hk) v x (r.run x hn)) :=
      p.mono fun r ↦ (hc (r.run x hn)).1
    _ ≤ A * (R * (2 * opt v x)) := by
      rw [p.mul]
      exact mul_le_mul_of_nonneg_left ((hp x hn).trans (mul_le_mul_of_nonneg_left ho hR)) hA
    _ = _ := by ring

private lemma round_transfer (hk : 1 ≤ k) (hR : 0 ≤ R)
    (hd : ∀ x y : X, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ 2 ^ levels k)
    (hp : @Competitive X S (rounded X hk) _ v p R) : Competitive v p (4 * R) := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num]
  exact competitive_of_rounded hk (by norm_num) hR
    (fun x y h ↦ (round_bounds hk (hd x y h).1 (hd x y h).2).2.2) hp

/-- The input to the existing distance reduction, including all shorter
histories and zero optimum. -/
theorem IntegerNormalized.normalized (h : IntegerNormalized k R) (hk : 1 ≤ k)
    (hR : 0 ≤ R) : Normalized k (4 * R) := by
  intro X S m _ _ v hv hs hd
  obtain ⟨q, hq⟩ := @h X S (rounded X hk) _ _ v hv hs (by
    intro x y hn
    obtain ⟨hl, hu, _⟩ := round_bounds hk (hd x y hn).1 (hd x y hn).2
    exact ⟨hl, hu, ⌈min (dist x y) ((k : ℝ) ^ 2)⌉₊, rfl⟩)
  exact ⟨_, round_transfer hk hR hd
    (@competitive_of_full X S (rounded X hk) _ R v q hq)⟩

/-- For a fixed copy count, the rounded guarantee lifts to every placement,
including in infinite spaces. -/
theorem IntegerNormalized.everyMetric (h : IntegerNormalized k R)
    (hk : 1 ≤ k) (hR : 1 ≤ R) (v : Fin k → X) :
    ∃ p : Algorithm X (Fin k), Competitive v p (1 + 24 * (4 * R)) := by
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  apply reduce_to_normalized v (by linarith)
  rw [Fintype.card_fin]
  exact h.normalized hk (zero_le_one.trans hR)

/-- One absolute constant for all integer instances yields the cost target
with absolute constant `97 * C`. -/
theorem matchingBound_of_integer
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      IntegerNormalized k (C * (10 + Real.log k) *
        (1 + Real.log (10 + Real.log k)) ^ logLogPower)) :
    MatchingBound := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨97 * C, by linarith, ?_⟩
  intro X _ k hk v
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have hK : 1 ≤ 10 + Real.log k := by linarith
  have hL : 1 ≤ 1 + Real.log (10 + Real.log k) :=
    le_add_of_nonneg_right (Real.log_nonneg hK)
  have hR := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hK)
    (one_le_pow₀ (n := logLogPower) hL)
  obtain ⟨p, hp⟩ := (hc k hk).everyMetric hk hR v
  refine ⟨p, ?_⟩
  intro n x hn
  exact (hp x hn).trans (mul_le_mul_of_nonneg_right (by linarith) (opt_nonneg hn))

end OnlineMetricMatching.PathAllocation
