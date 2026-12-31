module

public import OnlineMetricMatching.GuideCosts.EndpointWeights
public import OnlineMetricMatching.BelowCut.PathWeight
public import OnlineMetricMatching.Redirection.FiniteLotteries

/-!
# Paying either endpoint with the same split estimate

The incidence term in the weight covers the first window directly.
Beyond it the baseline suffices because the cube of the period equals
two to the window length. The geometric tail costs one further unit.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable {Ω : Type} (P : Lottery Ω) (F : ℕ → Ω → Prop)

lemma mean_sum {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ) :
    P.mean (fun a ↦ ∑ i ∈ s, g i a) = ∑ i ∈ s, P.mean (g i) := by
  simp only [Lottery.mean,mul_sum]
  rw [sum_comm]

def hit (k c : ℕ) (F : ℕ → Prop) := ∑ j ∈ Icc c (L k), ind (F j)

lemma hit_nn {c : ℕ} {f : ℕ → Prop} : 0 ≤ hit k c f :=
  sum_nonneg fun _ _ ↦ Scales.ind_nn _

lemma hit_ge {c : ℕ} {f : ℕ → Prop} (hc : c ≤ j) (hj : j ≤ L k) (h : f j) :
    1 ≤ hit k c f := by
  apply le_trans _ (single_le_sum (f := fun i ↦ ind (f i))
    (fun _ _ ↦ Scales.ind_nn _) (mem_Icc.mpr ⟨hc,hj⟩))
  simp [ind,h]

lemma hit_bound {c : ℕ} {M b : ℝ} (hb : 0 ≤ b)
    (hnear : ∀ j ∈ Icc c (L k), j ≤ c + q k →
      M * P.mean (fun ω ↦ ind (F j ω)) ≤ b)
    (hfar : ∀ j ∈ Icc c (L k), c + q k < j →
      M * P.mean (fun ω ↦ ind (F j ω)) ≤ 2^(c+q k) / 2^j * b) :
    P.mean (fun ω ↦ M * hit k c (fun j ↦ F j ω)) ≤ (q k + 2 : ℝ) * b := by
  rw [Lottery.mul]
  unfold hit
  rw [mean_sum,mul_sum]
  let n := c + q k
  let S := Icc c (L k)
  rw [← sum_filter_add_sum_filter_not S (fun i ↦ i ≤ n)]
  have hn : (S.filter (· ≤ n)).card ≤ q k + 1 := by
    apply le_trans (card_le_card (t := Icc c n) ?_)
    · rw [Nat.card_Icc]; unfold n; omega
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have ht : S.filter (fun i ↦ ¬i ≤ n) = Ioc n (L k) := by
    ext i
    simp only [S,mem_filter,mem_Icc,mem_Ioc]
    unfold n
    omega
  rw [ht]
  apply (add_le_add (sum_le_sum fun i hi ↦ hnear i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    (sum_le_sum fun i hi ↦ hfar i (mem_Icc.mpr ⟨by
      have := (mem_Ioc.mp hi).1
      omega,(mem_Ioc.mp hi).2⟩) (mem_Ioc.mp hi).1)).trans
  rw [sum_const,nsmul_eq_mul,← sum_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  have hc : ((S.filter (· ≤ n)).card : ℝ) ≤ q k + 1 := by exact_mod_cast hn
  linarith [Redirection.tail_series n (L k)]

lemma endpoint_mean {b : ℝ} (hb : 0 ≤ b) (he : endpoint k u σ r c x)
    (hf : ∀ j ∈ levels k, R j * P.mean (fun ω ↦ ind (F j ω)) ≤ b / w k u σ r j x) :
    P.mean (fun ω ↦ (m k^2 * R c) * ind (∃ j ∈ levels k, c ≤ j ∧ F j ω)) ≤
      (q k + 2 : ℝ) * b := by
  have hm := m_pos k
  apply le_trans _ (hit_bound P F (c := c) (M := m k^2 * R c) hb ?_ ?_)
  · apply P.mono
    intro ω
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (R_pos _).le)
    unfold ind
    split
    · rename_i h
      obtain ⟨j,hj,hl,hf⟩ := h
      exact hit_ge hl (Nat.le_of_lt_succ (mem_range.mp hj)) hf
    exact hit_nn
  · intro j hj hu
    obtain ⟨hl,ht⟩ := mem_Icc.mp hj
    have hv := (le_div_iff₀ (w_pos u σ r j x)).mp
      (hf j (mem_range.mpr (Nat.lt_succ_of_le ht)))
    have hn : 0 ≤ P.mean (fun ω ↦ ind (F j ω)) := sum_nonneg fun i _ ↦
      mul_nonneg (P.nonneg i) (Scales.ind_nn _)
    have hj' := R_pos j
    apply le_trans _ ((mul_le_mul_of_nonneg_left (w_endpoint he hl hu)
      (mul_nonneg hj'.le hn)).trans hv)
    exact le_of_eq (by field_simp)
  intro j hj _
  have hv := (hf j (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))).trans
    (div_le_div_of_nonneg_left hb (inv_pos.mpr hm) (w_lower u σ r j x))
  rw [div_inv_eq_mul] at hv
  rw [pow_add,q_pow]
  have hj' := R_pos j
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' hj').mpr hv)
    (mul_nonneg (sq_nonneg _) (R_pos c).le)).trans_eq
  unfold R
  ring

theorem endpoint_charge_le [Fintype S] {n : ℕ} {v : S → X} {s : Fin n → X}
    {h : n ≤ Fintype.card S} {i : Fin n} {P : Lottery (World X S)} {b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hf : ∀ j ∈ levels k, R j * P.mean (fun o ↦
      ind (first k u σ N o.1 j (s i) (target r v s h i o))) ≤ C * b / w k u σ r j (s i)) :
    EndpointChargeBound k u σ N r v P s h i b ((q k + 2 : ℝ) * C) := by
  intro c _ he
  rw [mul_assoc (q k + 2 : ℝ)]
  exact endpoint_mean P (fun j o ↦ first k u σ N o.1 j (s i) (target r v s h i o))
    (mul_nonneg hC hb) he hf

end OnlineMetricMatching.SegmentGuides.Online
