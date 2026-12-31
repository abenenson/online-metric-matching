module

public import OnlineMetricMatching.TreeRule.SplitLevels
public import OnlineMetricMatching.TreeRule.NodeExcess
public import OnlineMetricMatching.BelowCut.DepthSum
public import OnlineMetricMatching.SplitCompetition.ColorCoins

/-!
# From branching to a path bound

A degree bound throughout the subtree controls the number of descendants at each
depth. Applying geometric decay first in depth and then along the path limits
the charge to the scale of its upper cut.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable {H : Tree.Hierarchy X} {d : ℕ}

omit [MetricSpace X] in
/-- Sum the log degrees along the subtree. The two boundary powers telescope. -/
lemma descendant_bound {v : ℝ} (hl : l ≤ c) (hc : c ≤ H.J + 1) (hd : d ≤ l) (x : X)
    (hb : ∀ i < c, ∀ y ∈ H.cell l x,
      ((H.below i (H.cell (i+1) y)).card : ℝ) ≤ exp (2^(c-i) * v)) :
    ((H.below (l-d) (H.cell l x)).card : ℝ) ≤
      exp ((2^(c-(l-d)+1) - 2^(c-l+1)) * v) := by
  induction d generalizing l x with
  | zero =>
    rw [Nat.sub_zero,H.below_node ⟨x,rfl⟩ ⟨x,H.mem ..⟩,card_singleton,Nat.cast_one,
      sub_self,zero_mul,exp_zero]
  | succ d ih =>
    obtain _|l := l
    · omega
    have hl' : l ≤ H.J := by omega
    have he := hb l hl x (H.mem ..)
    rw [Nat.succ_sub_succ,H.below_union hl' ⟨x,rfl⟩,
      show c-(l+1)+1 = c-l by omega,
      show ((2:ℝ)^(c-(l-d)+1) - 2^(c-l)) * v =
        2^(c-l)*v + (2^(c-(l-d)+1) - 2^(c-l+1))*v by rw [pow_succ 2 (c-l)]; ring,
      exp_add]
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun w hw ↦ ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    apply ih (by omega) (by omega)
    intro i hi w hw
    apply hb i hi
    rw [← H.same _ _ _ hy]
    exact H.refine _ hl' _ hw

omit [MetricSpace X] in
lemma weight_series (H : Tree.Hierarchy X) (j : ℕ) (x : X) :
    H.weight j (H.cell (j+1) x) = 1 + ∑ t ∈ Icc 1 (j+1), Scales.decay t *
      (1 + log (H.below (j+1-t) (H.cell (j+1) x)).card) := by
  unfold Tree.Hierarchy.weight
  congr 1
  refine sum_bij (fun d _ ↦ d.val + 1) (fun d _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun d _ e _ he ↦ Fin.ext (by omega)) ?_ ?_
  · intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
    exact ⟨⟨i-1, by omega⟩, mem_univ _, by simp; omega⟩
  · intro d _
    rw [Nat.succ_sub_succ, one_div, inv_pow, Scales.decay, Nat.cast_add, Nat.cast_one,
      show (d.val : ℝ) + 1 + 1 = d.val + 2 by ring]
    rfl

omit [MetricSpace X] in
lemma below_pos (H : Tree.Hierarchy X) (j i : ℕ) (x : X) :
    0 < ((H.below i (H.cell j x)).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (H.below i (H.cell j x)).Nonempty from
    ⟨_,mem_image_of_mem _ (H.mem j x)⟩)

lemma global_count (hk : Space k X) (H : Tree.Hierarchy X) (j i : ℕ) (x : X) :
    1 + log (H.below i (H.cell j x)).card ≤ Scales.K k := by
  have hc : (H.below i (H.cell j x)).card ≤ k :=
    card_image_le.trans ((card_le_univ _).trans hk.size)
  unfold Scales.K
  linarith [log_le_log (below_pos H j i x) (Nat.cast_le.mpr hc)]

omit [MetricSpace X] in
lemma weight_nonneg (H : Tree.Hierarchy X) (j : ℕ) (x : X) :
    0 ≤ H.weight j (H.cell (j+1) x) := by
  rw [weight_series]
  refine add_nonneg zero_le_one (sum_nonneg fun t _ ↦ mul_nonneg
    (by unfold Scales.decay; positivity) (add_nonneg zero_le_one (log_nonneg ?_)))
  have := below_pos H (j+1) (j+1-t) x
  norm_cast at this ⊢

lemma path_bound (hk : Space k X) {c : ℕ} {v : ℝ} (hv : 1 ≤ v)
    (hc : c ≤ H.J+1) (x : X)
    (hb : ∀ i < c, ∀ y ∈ H.cell c x,
      ((H.below i (H.cell (i+1) y)).card : ℝ) ≤ exp (2^(c-i) * v)) :
    ∑ j ∈ range c, 2^j * H.weight j (H.cell (j+1) x) ≤
      decayLoss k * (decayLoss k * (2 * v)) * 2^c := by
  let u := fun d ↦ H.weight (c-d) (H.cell (c-d+1) x)
  have hK : Scales.K k ≤ 2 ^ q k := (K_lower k).trans (by rw [q_pow]; exact (cube k).1)
  have he := decayLoss_ge k
  have hv' : 1 ≤ 2 * v := by linarith
  have hp : 0 ≤ v := by linarith
  have hw := one_le_mul_of_one_le_of_one_le he hv'
  have hs : 1 + ∑ d ∈ Icc 1 c, Scales.decay d * u d ≤
      decayLoss k * (decayLoss k * (2 * v)) := by
    refine decay_bound k c hw u ?_ ?_
    · intro d _
      unfold u
      rw [weight_series,mul_left_comm]
      have h : 1 ≤ (2:ℝ)^q k * (2*v) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hv'
      refine decay_bound k _ h _ ?_ ?_ <;> intro t ht <;>
        exact (global_count hk H _ _ x).trans (hK.trans
          ((le_mul_of_one_le_right (by positivity) hv').trans
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))))
    intro d hd
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
    unfold u
    rw [weight_series,mul_left_comm]
    have h : 1 ≤ (2:ℝ)^d * (2*v) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hv'
    refine decay_bound k _ h _ (fun t _ ↦ (global_count hk H _ _ x).trans
      (hK.trans (le_mul_of_one_le_right (by positivity) h))) ?_
    intro t ht
    have hb' := descendant_bound (H := H) (l := c-d+1) (v := v) (by omega) hc
      (mem_Icc.mp ht).2 x (fun i hi y hy ↦ hb i hi y (H.nested hc (by omega) x hy))
    have hl := log_le_log (below_pos H _ _ x) hb'
    have := (mem_Icc.mp ht).2
    rw [log_exp,show c-(c-d+1-t)+1 = t+d by omega,pow_add] at hl
    have hv₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 2))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := d) (by norm_num : (1:ℝ) ≤ 2)) hv)
    linarith [show 0 ≤ (2:ℝ)^(c-(c-d+1)+1) * v by positivity]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [add_mul,sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [show range c = (Icc 1 c).image (fun d ↦ c-d) by
    ext j
    simp only [mem_range,mem_image,mem_Icc]
    exact ⟨fun hj ↦ ⟨c-j,by omega,by omega⟩,by rintro ⟨i,hi,rfl⟩; omega⟩]
  have hinj : Set.InjOn (fun d ↦ c-d) ↑(Icc 1 c) := by
    intro i hi j hj h
    simp only [mem_coe,mem_Icc] at hi hj
    dsimp at h
    omega
  rw [sum_image hinj]
  refine sum_le_sum fun d hd ↦ ?_
  have hn : 0 ≤ u d := weight_nonneg ..
  change (2:ℝ)^(c-d) * u d ≤ Scales.decay d * u d * 2^c
  rw [mul_right_comm,show (2:ℝ)^c = 2^d * 2^(c-d) by rw [← pow_add,Nat.add_sub_of_le
    (mem_Icc.mp hd).2],← mul_assoc,Scales.decay,mul_right_comm ((2:ℝ)^d)⁻¹,
    inv_mul_cancel₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))) hn

end OnlineMetricMatching.SegmentGuides
