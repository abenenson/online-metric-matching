module

public import OnlineMetricMatching.Redirection.StopPayment
public import OnlineMetricMatching.GuideCosts.EndpointWeights
public import OnlineMetricMatching.GrowthAndCuts.ProtectedPositions

/-!
# Expected toll of a single guide

Sum the split estimates inside the source segment, using its length bound.
The two endpoint estimates use the same step budget, as does the signed
change of stop price. Averaging first keeps this last payment signed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable [Fintype S] {n : ℕ} {v : S → X} {s : Fin n → X} {h : n ≤ Fintype.card S}
  {i : Fin n} {P : Lottery (World X S)} {b C : ℝ}

lemma travel_mean (hk : Space k X) (hb : 0 ≤ b) (hf : ∀ j ∈ levels k, R j * P.mean (fun o ↦
    ind (first k u σ N o.1 j (s i) (target r v s h i o))) ≤ b / w k u σ r j (s i)) :
    P.mean (fun o ↦ travel k u σ N o.1 r (s i) (target r v s h i o)) ≤ lengthLoss k * b := by
  have hm := m_pos k
  unfold travel
  rw [mean_sum]
  apply le_trans (b := ∑ _j ∈ segment k u σ r (s i), b / m k)
  · refine sum_le_sum fun j hj ↦ ?_
    rw [Lottery.mul]
    obtain ⟨hl,hr⟩ := mem_filter.mp hj
    exact (hf j hl).trans (div_le_div_of_nonneg_left hb hm (w_segment hr))
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (segment_length hk u σ r (s i))
    (div_nonneg hb hm.le)).trans
  rw [mul_assoc,mul_div_cancel₀ _ hm.ne']

lemma upper_mean (hb : 0 ≤ b) (hC : 0 ≤ C) (he : EndpointChargeBound k u σ N r v P s h i b C) :
    P.mean (fun o ↦ upper k u σ N o.1 r (s i) (target r v s h i o)) ≤ C * b := by
  by_cases hu : present k u σ r (s i) ∧ U k u σ r (s i) < L k
  · simp only [upper,ite_eq_left hu]
    have hc := (mem_filter.mp (upper_cut hu.1 hu.2).1).1
    exact he _ hc ((endpoint_iff hc).mpr ⟨hu.1,Or.inr rfl⟩)
  simp only [upper,ite_eq_right hu,Lottery.const]
  exact mul_nonneg hC hb

lemma stop_mean (hb : 0 ≤ b) (hC : 0 ≤ C) (he : EndpointChargeBound k u σ N r v P s h i b C) :
    P.mean (fun o ↦ Z k u σ r (s i) *
      ind (separatedAbove k u σ N o.1 (D k u σ r (s i)) (s i) (target r v s h i o))) ≤ C * b := by
  by_cases hd : 0 < D k u σ r (s i)
  · have hp : present k u σ r (s i) := by
      by_contra hn
      simp [D,hn] at hd
    have hc := (mem_filter.mp (lower_cut hp hd).1).1
    simp only [Z,ite_eq_left hd]
    exact he _ hc ((endpoint_iff hc).mpr ⟨hp,Or.inl rfl⟩)
  simp only [Z,ite_eq_right hd,zero_mul,Lottery.const]
  exact mul_nonneg hC hb

def tollFactor (k : ℕ) := lengthLoss k + 2 * (q k + 2 : ℝ) + 1

lemma toll_mean (hk : Space k X) (hb : 0 ≤ b) (hC : 0 ≤ C) (hf : ∀ j ∈ levels k,
    R j * P.mean (fun o ↦ ind (first k u σ N o.1 j (s i) (target r v s h i o))) ≤
      C * b / w k u σ r j (s i))
    (hz : P.mean (fun o ↦ Z k u σ r (target r v s h i o) - Z k u σ r (s i)) ≤ C * b) :
    P.mean (fun o ↦ toll k u σ N o.1 r (s i) (target r v s h i o)) ≤ tollFactor k * C * b := by
  have he := endpoint_charge_le hb hC hf
  unfold toll lower
  rw [Lottery.add,Lottery.add,Lottery.add]
  apply (add_le_add (add_le_add (travel_mean hk (mul_nonneg hC hb) hf)
    (upper_mean hb (by positivity) he)) (add_le_add hz (stop_mean hb (by positivity) he))).trans
  unfold tollFactor
  exact le_of_eq (by ring)

lemma guide_total (hk : Space k X) (hC : 0 ≤ C) (hd : GuideBudgetBound k u σ N v P C)
    (hr : r ∈ guides k) (s : Fin n → X) (h : n ≤ Fintype.card S) :
    ∑ i, P.mean (fun o ↦ toll k u σ N o.1 r (s i) (target r v s h i o)) ≤
      (tollFactor k * C * 4) * Guides.guideOpt (guideDist k u σ N r) v s := by
  obtain ⟨a,ha,hi⟩ := hd r hr s h
  apply (sum_le_sum (s := univ) fun i _ ↦
    toll_mean hk (hi i).1 hC (hi i).2.1 (hi i).2.2).trans
  rw [← mul_sum,mul_assoc (tollFactor k * C)]
  exact mul_le_mul_of_nonneg_left ha (by unfold tollFactor lengthLoss; positivity)

end OnlineMetricMatching.SegmentGuides.Online
