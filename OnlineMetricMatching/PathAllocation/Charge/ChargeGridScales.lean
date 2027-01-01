module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowCharge

/-!
# Uniform bounds for the sampled menu

All powers use base k+1, including when there is only one copy.
The estimate on the menu sums over its entire table, so it is uniform
in the depth cutoff and in the choice of tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ChargeGrid
open Finset
open scoped Classical BigOperators
open SampleTree (K L depth top)
open SampleMenu (B Choice lo bins)
open OfferBudget (level level_pos)
open RowCharge (xi referenceLaw)
open SampleRow (last refinedHit F)

variable {k m n : ℕ} {a b : ℝ}

/-- Polynomial envelope for the magnitude and reciprocal estimates. -/
def P (k n : ℕ) : ℝ := ((k : ℝ) + 1) ^ n

theorem pos (k n : ℕ) : 0 < P k n := by unfold P; positivity

theorem monoP (k : ℕ) {m n : ℕ} (h : m ≤ n) : P k m ≤ P k n :=
  pow_le_pow_right₀ (by simp) h

theorem oneP (k n : ℕ) : 1 ≤ P k n := one_le_pow₀ (by simp)

theorem mulP (ha : a ≤ P k m) (hb : b ≤ P k n) (hb' : 0 ≤ b) :
    a * b ≤ P k (m+n) := by
  rw [P, pow_add]
  exact mul_le_mul ha hb hb' (pos k m).le

theorem sumP {I : Type*} [Fintype I] {f : I → ℝ}
    (hc : (Fintype.card I : ℝ) ≤ P k m) (hf : ∀ i, f i ≤ P k n) :
    ∑ i, f i ≤ P k (m+n) := by
  refine (sum_le_sum (s := univ) (fun i _ ↦ hf i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mulP hc le_rfl (pos k n).le

theorem castP (k : ℕ) : (k : ℝ) ≤ P k 1 := by simp [P]

variable (hk : 1 ≤ k)
include hk

theorem constP (h : a ≤ 2 ^ n) : a ≤ P k n := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith) n)

theorem addP (ha : a ≤ P k n) (hb : b ≤ P k n) : a + b ≤ P k (1+n) := by
  refine (add_le_add ha hb).trans ?_
  rw [← two_mul]
  exact mulP (constP hk (by norm_num : (2:ℝ) ≤ 2^1)) le_rfl (pos k n).le

omit hk in
theorem powP (n : ℕ) : (k : ℝ)^n ≤ P k n :=
  pow_le_pow_left₀ (by positivity) (by simp) n

omit hk in
theorem clog_two {u : ℕ} (h : 1 ≤ u) : 2 ^ Nat.clog 2 u ≤ 2*u := by
  rcases h.eq_or_lt with rfl | hu
  · simp
  have hp := Nat.clog_pos (b := 2) (by decide) hu
  have ht := Nat.pow_pred_clog_lt_self 2 hu
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]
  omega

theorem dyad_top : (2 : ℝ) ^ top k ≤ 32 * (k : ℝ)^12 := by
  have := clog_two (show 1 ≤ 16*k^12 by have : 0 < k := hk; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [← mul_assoc] at this
  exact_mod_cast this

private theorem dyad_bound : (2 : ℝ) ^ top k ≤ P k 17 :=
  (dyad_top hk).trans (mulP (constP hk (by norm_num : (32:ℝ) ≤ 2^5))
    (powP (k := k) 12) (by positivity))

theorem lo_bounds (a : B k) : 1 ≤ lo a ∧ lo a ≤ P k 17 := by
  have h : a.val ≤ top k := Nat.le_of_lt_succ (mem_range.mp a.property)
  exact ⟨one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2),
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans (dyad_bound hk)⟩

theorem bins_card : (Fintype.card (B k) : ℝ) ≤ P k 17 := by
  refine le_trans ?_ (dyad_bound hk)
  rw [SampleRow.bin_count]
  exact_mod_cast (show top k + 1 ≤ 2 ^ top k from Nat.lt_pow_self (by decide))

private theorem level_bound : (4 : ℝ) ^ topLevel k ≤ P k 5 := by
  have h : (4 : ℝ) ^ topLevel k ≤ 8 * (k : ℝ)^2 := by exact_mod_cast (topLevel_bounds hk).2
  exact h.trans (mulP (constP hk (by norm_num : (8:ℝ) ≤ 2^3)) (powP (k := k) 2) (by positivity))

theorem level_bounds (i : Fin (topLevel k+1)) : 1 ≤ level i ∧ level i ≤ P k 5 :=
  ⟨one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4),
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_of_lt_succ i.isLt)).trans
      (level_bound hk)⟩

theorem levels_card : (Fintype.card (Fin (topLevel k+1)) : ℝ) ≤ P k 5 := by
  refine le_trans ?_ (level_bound hk)
  rw [Fintype.card_fin]
  exact_mod_cast (show topLevel k + 1 ≤ 4 ^ topLevel k from Nat.lt_pow_self (by decide))

theorem choice_card : (Fintype.card (Choice (topLevel k) k) : ℝ) ≤ P k 23 := by
  rw [Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mulP (levels_card hk) (addP hk (bins_card hk) (oneP ..)) (by positivity)

omit hk in
private theorem bits_bound {x : ℝ} (hx : 1 ≤ x) : bits x ≤ 2*x - 1 := by
  linarith [OfferBudget.bits_le hx, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]

theorem K_bounds : 1 ≤ K k ∧ K k ≤ P k 6 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold SampleTree.K
  constructor
  · linarith [Real.log_nonneg h, log_bits h]
  refine addP hk (constP hk (by norm_num : (10:ℝ) ≤ 2^5)) ?_
  exact (bits_bound h).trans ((sub_le_self _ zero_le_one).trans
    ((mulP (constP hk (by norm_num : (2:ℝ) ≤ 2^1)) (castP k) (by positivity)).trans
      (monoP k (by decide))))

theorem L_bound : (L k : ℝ) ≤ P k 7 := by
  obtain ⟨hl,hu⟩ := K_bounds hk
  have hn := div_nonneg (Real.log_nonneg hl) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold SampleTree.L
  rw [Nat.cast_add, Nat.cast_one, natCast_ceil_eq_intCast_ceil hn]
  refine le_trans ?_ (mulP (constP hk (by norm_num : (2:ℝ) ≤ 2^1)) hu
    (zero_le_one.trans hl))
  change 1 + bits (K k) ≤ _
  linarith [bits_bound hl]

variable {X : Type} [Fintype X] [MetricSpace X]
    (D : SiteMetric X) (ω : Tape X (topLevel k+1)) (J : ℕ) (x : X)
    (i : Fin (topLevel k+1)) (u : B k) (c : Choice (topLevel k) k)

/-- Missing entries are the only possible zero weights. -/
theorem weight_bounds :
    let w := SampleMenu.weight D ω k J x i u c
    w ≤ 1 ∧ (w = 0 ∨ 1 / P k 17 ≤ w) := by
  refine ⟨(SampleMenu.bounds D ω k J x i u c).1.2, ?_⟩
  have aux (w b : ℝ) (p : Prop) (hw : 1 / P k 17 ≤ w) :
      (SampleMenu.quoteAt i w b p).1 = 0 ∨ 1 / P k 17 ≤ (SampleMenu.quoteAt i w b p).1 := by
    unfold SampleMenu.quoteAt
    split
    · exact Or.inr hw
    · exact Or.inl rfl
  have h := (lo_bounds hk u).1
  have ht := (div_le_one (pos k 17)).mpr (oneP k 17)
  unfold SampleMenu.weight
  rcases c with ⟨j,_|v⟩
  · exact aux _ _ _ (le_min ht (div_le_div₀ (by linarith) (by linarith)
      (level_pos j) ((level_bounds hk j).2.trans (monoP k (by decide)))))
  · exact aux _ _ _ (le_min ht (div_le_div₀ (by linarith) (by linarith)
      (SampleMenu.lo_pos v) (lo_bounds hk v).2))

variable (hc : Fintype.card X ≤ k)
include hc

omit hk in
private theorem count_bound {A : Type} (f : X → A) {s : ℝ} (hs : 0 ≤ s) :
    bits (count f x s) ≤ K k := by
  have hu : count f x s ≤ k := Nat.cast_le.mpr (card_image_le.trans ((card_le_univ _).trans hc))
  exact (bits_mono (zero_lt_one.trans_le (count_one f x hs)) hu).trans
    (by unfold SampleTree.K; linarith)

theorem budget_bound : SampleMenu.budget D ω k J x i u c ≤ P k 13 := by
  have hK := (K_bounds hk).1
  have aux (w b : ℝ) (p : Prop) (j : Fin (topLevel k+1)) (hb : b ≤ 4*K k*level j) :
      (SampleMenu.quoteAt i w b p).2 ≤ P k 13 := by
    unfold SampleMenu.quoteAt
    split
    · exact hb.trans (mulP (mulP (constP hk (by norm_num : (4:ℝ) ≤ 2^2))
        (K_bounds hk).2 (by linarith)) (level_bounds hk j).2 (level_pos j).le)
    · exact (level_bounds hk i).2.trans (monoP k (by decide))
  unfold SampleMenu.budget
  rcases c with ⟨j,_|v⟩
  · refine aux _ _ _ j ?_
    unfold SampleMenu.near nearBudget
    have hj := level_pos j
    split
    · have ha := pop_one x (show 0 ≤ 512 * level j by positivity)
      have hb := pop_one x (show 0 ≤ level j / 512 by positivity)
      have hp : pop x (512 * level j) ≤ k := Nat.cast_le.mpr ((card_le_univ _).trans hc)
      have hr := bits_mono (div_pos (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb))
        ((div_le_self (zero_le_one.trans ha) hb).trans hp)
      have ht := count_bound x hc ((SampleTree.budgetTape D _).raw ω j)
        (show 0 ≤ level j / 8 by positivity)
      rw [mul_comm (4*K k)]
      apply mul_le_mul_of_nonneg_left _ hj.le
      unfold SampleTree.K at *
      linarith
    · exact le_rfl
  · refine aux _ _ _ j ?_
    unfold SampleMenu.far
    rw [mul_comm (4*K k)]
    have hv := SampleMenu.lo_pos v
    refine mul_le_mul_of_nonneg_left ?_ (level_pos j).le
    exact (count_bound x hc _ (by positivity)).trans (by linarith)

theorem F_bounds : 0 ≤ F D ω k J x u ∧ F D ω k J x u ≤ P k 41 := by
  unfold SampleRow.F
  rw [← SampleMenu.total_budget]
  have hn (j d) := (level_pos j).le.trans (SampleMenu.large D ω k J x j u d)
  constructor
  · exact sum_nonneg fun j _ ↦ sum_nonneg fun d _ ↦
      mul_nonneg (SampleMenu.weight_nn ..) (hn j d)
  · refine sumP (n := 36) (levels_card hk) fun j ↦ sumP (n := 13) (choice_card hk) fun d ↦ ?_
    exact (mul_le_of_le_one_left (hn j d) (SampleMenu.bounds D ω k J x j u d).1.2).trans
      (budget_bound hk D ω J x j u d hc)
end OnlineMetricMatching.PathAllocation.ChargeGrid
