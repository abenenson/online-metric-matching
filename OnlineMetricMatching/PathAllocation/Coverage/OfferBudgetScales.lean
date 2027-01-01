module

public import OnlineMetricMatching.PathAllocation.Coverage.CoverageOffers
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Geometric scales for the distance-bin offers -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfferBudget
open Finset Real
open scoped Classical

variable {N J L : ℕ} {K a C : ℝ}

def level (i : Fin N) : ℝ := 4 ^ i.val
def dyad (h : ℕ) : ℝ := 2 ^ h

theorem level_pos (i : Fin N) : 0 < level i := by unfold level; positivity
theorem dyad_pos (h : ℕ) : 0 < dyad h := by unfold dyad; positivity

theorem level_gap {i j : Fin N} (h : i < j) : 2 * level i ≤ level j := by
  have he : 4 * level i ≤ level j := by
    unfold level
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  linarith [level_pos i]

theorem dyad_gap {h k : ℕ} (hlt : h < k) : 2 * dyad h ≤ dyad k := by
  unfold dyad
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hlt

def below (J : ℕ) (i : Fin N) := univ.filter fun j => j < i ∧ i.val ≤ j.val + J
def above (J : ℕ) (j : Fin N) := univ.filter fun i => j < i ∧ i.val ≤ j.val + J

theorem card_below (i : Fin N) : (below J i).card ≤ J := by
  apply le_trans _ (card_range J).le
  apply card_le_card_of_injOn (fun j => i.val - j.val - 1)
  · intro j hj
    obtain ⟨_,h,h'⟩ := mem_filter.mp hj
    exact mem_range.mpr (by dsimp; omega)
  intro j hj k hk he
  have h := (mem_filter.mp hj).2
  have h' := (mem_filter.mp hk).2
  dsimp at he
  omega

theorem card_above (j : Fin N) : (above J j).card ≤ J := by
  apply le_trans _ (card_range J).le
  apply card_le_card_of_injOn (fun i => i.val - j.val - 1)
  · intro i hi
    obtain ⟨_,h,h'⟩ := mem_filter.mp hi
    exact mem_range.mpr (by dsimp; omega)
  intro i hi k hk he
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hk).2
  dsimp at he
  omega

/-- A geometric sequence can be truncated by an arbitrary finite set. -/
theorem geometric {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (pos : ∀ i, 0 < f i) (gap : ∀ i j, i ≠ j → 2 * f i ≤ f j ∨ 2 * f j ≤ f i)
    {b : ℝ} (hb : 0 ≤ b) (bound : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ 2*b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]; positivity
    obtain ⟨i,hi,hm⟩ := exists_max_image s f h
    have hrest := ih _ (erase_ssubset hi) (b := f i / 2) (by linarith [pos i]) (by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rcases gap j i hne with he | he <;> linarith [hm j hj, pos i])
    rw [← add_sum_erase _ _ hi]
    linarith [bound i hi]

def radii (T : Finset ℕ) (a q : ℝ) :=
  T.filter fun h => a ≤ dyad h ∧ dyad h < q/64

def nearWeight (a q : ℝ) := min 1 (512*a/q)
def farWeight (a H : ℝ) := min 1 (4*a/H)

/-- Nonhome weight before any deletions by the budget or split tests. -/
def W (T : Finset ℕ) (J : ℕ) (a : ℝ) (i : Fin N) :=
  ∑ j ∈ below J i, (nearWeight a (level j) + ∑ h ∈ radii T a (level j), farWeight a (dyad h))

/-- At most two radii lie in [a,4a). The remaining weights sum to at
most two by geometric decay. This works even when a is not dyadic. -/
theorem dyadic_weight_le (s : Finset ℕ) (ha : 0 < a) (hs : ∀ h ∈ s, a ≤ dyad h) :
    ∑ h ∈ s, farWeight a (dyad h) ≤ 4 := by
  let u := s.filter fun h => dyad h < 4*a
  have hu : u.card ≤ 2 := by
    rcases u.eq_empty_or_nonempty with h | h
    · simp [h]
    let m := u.min' h
    have hm : a ≤ dyad m := hs m (mem_filter.mp (min'_mem _ h)).1
    have bounds (i) (hi : i ∈ u) : m ≤ i ∧ i < m+2 := by
      refine ⟨min'_le _ _ hi, ?_⟩
      by_contra! he
      have hg : dyad (m+2) ≤ dyad i := pow_le_pow_right₀ (by norm_num) he
      have heq : dyad (m+2) = dyad m * 4 := by unfold dyad; rw [pow_add]; ring
      linarith [(mem_filter.mp hi).2]
    apply le_trans _ (card_range 2).le
    apply card_le_card_of_injOn (fun i => i-m)
    · intro i hi
      exact mem_range.mpr (by have := bounds i hi; dsimp; omega)
    intro i hi j hj he
    have := bounds i hi
    have := bounds j hj
    dsimp at he
    omega
  have hgap (h k : ℕ) (hk : h < k) : 2 * (4*a / dyad k) ≤ 4*a / dyad h := by
    have hh := dyad_pos h
    have hpos := dyad_pos k
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (dyad_gap hk) ha.le]
  rw [← sum_filter_add_sum_filter_not s (fun h => dyad h < 4*a)]
  have he : ∑ h ∈ u, farWeight a (dyad h) ≤ 2 := by
    have hc : (u.card : ℝ) ≤ 2 := by exact_mod_cast hu
    exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => min_le_left ..)).trans (by simpa)
  have ht : ∑ h ∈ s.filter (fun h => ¬dyad h < 4*a), farWeight a (dyad h) ≤ 2 := by
    refine (sum_le_sum fun h _ => min_le_right 1 (4*a / dyad h)).trans ?_
    refine (geometric _ (fun h => 4*a/dyad h) (fun h => div_pos (by positivity) (dyad_pos h))
      (fun h k hne => (lt_or_gt_of_ne hne).elim (fun l => Or.inr (hgap _ _ l))
        (fun l => Or.inl (hgap _ _ l))) (by norm_num : (0:ℝ) ≤ 1) ?_).trans_eq (by norm_num)
    exact fun h hh => (div_le_one (dyad_pos h)).mpr (le_of_not_gt (mem_filter.mp hh).2)
  exact (add_le_add he ht).trans_eq (by norm_num)

theorem weight_le (T : Finset ℕ) (ha : 0 < a) (i : Fin N) : W T J a i ≤ 5 * J := by
  refine le_trans (sum_le_sum (g := fun _ => (5:ℝ)) fun j _ => ?_) ?_
  · have hw := dyadic_weight_le (radii T a (level j)) ha fun _ h => (mem_filter.mp h).2.1
    unfold nearWeight
    linarith [min_le_left (1:ℝ) (512*a/level j)]
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_below i)) (by norm_num)

/-- There are at most L dyadic radii near the coarse scale. For smaller
radii keep the split probability bound proportional to the radius. -/
theorem split_sum (i : Fin N) (s : Finset ℕ) (hs : ∀ h ∈ s, dyad h < level i)
    (p : ℕ → ℝ) (hp : ∀ h ∈ s, p h ≤ 1)
    (hb : ∀ h ∈ s, level i * p h ≤ C*K*(2*dyad h))
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hl : K ≤ dyad L) :
    ∑ h ∈ s, p h ≤ 4*C + L := by
  let m := 2*i.val
  have eq : level i = dyad m := by
    unfold level dyad m
    rw [pow_mul]; norm_num
  let small h := h + L ≤ m
  have hn : (s.filter (fun h => ¬small h)).card ≤ L := by
    apply le_trans _ (card_range L).le
    have hlt (h) (hh : h ∈ s) : h < m := by
      by_contra! hle
      have hu : dyad m ≤ dyad h := pow_le_pow_right₀ (by norm_num) hle
      linarith [hs h hh]
    apply card_le_card_of_injOn (fun h => m - h - 1)
    · intro h hh
      obtain ⟨he,hn⟩ := mem_filter.mp hh
      unfold small at hn
      exact mem_range.mpr (by have := hlt h he; dsimp; omega)
    intro h hh k hk he
    have h₁ := hlt h (mem_filter.mp hh).1
    have h₂ := hlt k (mem_filter.mp hk).1
    dsimp at he
    omega
  have hg : ∑ h ∈ s.filter small, K * dyad h ≤ 2 * level i := by
    by_cases h0 : K = 0
    · simp [h0, (level_pos i).le]
    have hk' := lt_of_le_of_ne hk (Ne.symm h0)
    apply geometric _ _ (fun h => mul_pos hk' (dyad_pos h)) _ (level_pos i).le
    · intro h hh
      have hle : h + L ≤ m := (mem_filter.mp hh).2
      have he : dyad (h+L) ≤ dyad m := pow_le_pow_right₀ (by norm_num) hle
      rw [eq]
      refine le_trans ?_ he
      unfold dyad
      rw [pow_add, mul_comm K]
      exact mul_le_mul_of_nonneg_left hl (dyad_pos h).le
    intro h k hne
    rcases lt_or_gt_of_ne hne with h | h
    · left; linarith [mul_le_mul_of_nonneg_left (dyad_gap h) hk]
    right; linarith [mul_le_mul_of_nonneg_left (dyad_gap h) hk]
  rw [← sum_filter_add_sum_filter_not s small]
  apply add_le_add
  · apply (mul_le_mul_iff_right₀ (level_pos i)).mp
    rw [mul_sum]
    refine (sum_le_sum (g := fun h => 2*C*(K*dyad h)) (fun h hh => ?_)).trans ?_
    · linarith [hb h (mem_filter.mp hh).1]
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hg hc]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun h hh => hp h (mem_filter.mp hh).1).trans ?_
  simpa using Nat.cast_le (α := ℝ) |>.mpr hn

theorem large_sum (N : ℕ) (ha : 0 < a) :
    ∑ i : Fin N, (if level i ≤ 256*a then level i else 0) ≤ 512*a := by
  rw [← sum_filter]
  refine (geometric _ level level_pos ?_ (by positivity : 0 ≤ 256*a)
    (fun _ hi => (mem_filter.mp hi).2)).trans_eq (by ring)
  exact fun _ _ h => (lt_or_gt_of_ne h).imp level_gap level_gap

variable {X : Type} [MetricSpace X] [Fintype X]

/-- A common population window for both raw and deterministic log ratios. -/
def window (x : X) (q : ℝ) := log (pop x (512*q) / pop x (q/512))

theorem pop_mono (x : X) {s t : ℝ} (h : s ≤ t) : pop x s ≤ pop x t :=
  pop_le (by rwa [dist_self, zero_add])

theorem window_nn (x : X) {q : ℝ} (hq : 0 < q) : 0 ≤ window x q :=
  log_nonneg ((one_le_div (lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity)))).mpr
    (pop_mono _ (by linarith)))

theorem narrow_le (x : X) {q : ℝ} (hq : 0 < q) :
    log (pop x q / pop x (q/8)) ≤ window x q := by
  have hp := pop_one x hq.le
  have hb := pop_one x (show 0 ≤ q/8 by positivity)
  have hc := pop_one x (show 0 ≤ q/512 by positivity)
  have hd := pop_one x (show 0 ≤ 512*q by positivity)
  exact log_le_log (div_pos (by linarith) (by linarith))
    (div_le_div₀ (by linarith) (pop_mono x (by linarith)) (by linarith)
      (pop_mono x (by linarith)))

/-- The endpoints differ by exactly nine powers of four, so all the
interior terms cancel, even for fewer than nine levels. -/
theorem overlap (x : X) (N : ℕ) {k : ℕ} (hn : Fintype.card X ≤ k)
    (hk : log k ≤ K) : ∑ i : Fin N, window x (level i) ≤ 9*K := by
  let f (n : ℕ) := log (pop x (4^n/512))
  have lo (n) : 0 ≤ f n := log_nonneg (pop_one _ (by positivity))
  have hi (n) : f n ≤ K := by
    have h : pop x (4^n/512) ≤ k := Nat.cast_le.mpr ((card_le_univ _).trans hn)
    exact (log_le_log (lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity))) h).trans hk
  have he (i : Fin N) : window x (level i) = f (9+i.val) - f i.val := by
    have hq := level_pos i
    have hp := pop_one x (show 0 ≤ 512*level i by positivity)
    have hb := pop_one x (show 0 ≤ level i/512 by positivity)
    rw [window, log_div (by linarith) (by linarith)]
    unfold f level
    rw [pow_add, show (4:ℝ)^9 * 4^i.val / 512 = 512 * 4^i.val by ring]
  simp_rw [he]
  rw [sum_sub_distrib, ← Finset.sum_range (fun i => f (9+i)), ← Finset.sum_range f]
  have heq := sum_range_add f 9 N
  rw [Nat.add_comm 9 N, sum_range_add] at heq
  have hle : ∑ i ∈ range 9, f (N+i) ≤ 9*K := by
    simpa using sum_le_sum (s := range 9) (f := fun i => f (N+i)) (g := fun _ => K)
      (fun i _ => hi (N+i))
  linarith [sum_nonneg (s := range 9) (fun i _ => lo i)]

end OnlineMetricMatching.PathAllocation.OfferBudget
