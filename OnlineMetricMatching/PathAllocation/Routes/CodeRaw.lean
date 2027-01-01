module

public import OnlineMetricMatching.PathAllocation.Coverage.CoverageOffers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A raw name distribution at one scale

At a fine scale choose a site in a neighborhood of all possible witnesses,
then choose a raw name near the site. Restricting the neighborhood to the
cell intersected with the ball works simultaneously for all witnesses.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

namespace CellData
open Real

variable {X C : Type} [MetricSpace X] [Fintype X] (D : CellData X C)

/-- Local consequences of the hierarchy. -/
structure Scales : Prop where
  diam : ∀ z y, D.v z → D.v y → dist z y ≤ D.r
  top : ∀ q ∈ D.Q, q ≤ D.r / 4
  next : ∀ q ∈ D.Q, q < D.r / 4 → 4*q ∈ D.Q
  gap : ∀ q ∈ D.Q, ∀ p ∈ D.Q, q < p → 4*q ≤ p

def cloud (x : X) (H q : ℝ) :=
  univ.filter fun y => ∃ z, D.v z ∧ dist z x ≤ H ∧ dist z y ≤ q/64

def uniform {T : Type} (s : Finset T) (t : T) : ℝ :=
  if t ∈ s then (s.card : ℝ)⁻¹ else 0

theorem uniform_nn {T : Type} (s : Finset T) (t : T) : 0 ≤ uniform s t := by
  unfold uniform; split <;> positivity

theorem uniform_sum {T : Type} [Fintype T] (s : Finset T) :
    ∑ t, uniform s t ≤ 1 := by
  simp only [uniform, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  by_cases h : (s.card : ℝ) = 0
  · simp [h]
  rw [mul_inv_cancel₀ h]

def rawProb (x : X) (H q : ℝ) (c : C) : ℝ :=
  if q ≤ 64*H then
    ∑ y, uniform (D.cloud x H q) y * uniform ((ball y (q/32)).image (D.raw q)) c
  else uniform ((ball x H).image (D.raw q)) c

theorem raw_nn (x : X) (H q : ℝ) (c : C) : 0 ≤ D.rawProb x H q c := by
  unfold rawProb
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (uniform_nn ..) (uniform_nn ..)
  exact uniform_nn ..

theorem raw_sum [Fintype C] (x : X) (H q : ℝ) : ∑ c, D.rawProb x H q c ≤ 1 := by
  unfold rawProb
  split_ifs
  · rw [sum_comm]
    refine le_trans (sum_le_sum fun y _ => ?_) (uniform_sum (D.cloud x H q))
    rw [← mul_sum]
    exact mul_le_of_le_one_right (uniform_nn ..) (uniform_sum _)
  exact uniform_sum _

variable {D} {x z : X} {H q B : ℝ}

private theorem cloud_bounds (ds : D.Scales) (h : D.Witness x z H B) :
    ball z (q/64) ⊆ D.cloud x H q ∧
    D.cloud x H q ⊆ ball z (2 * min H D.r + q/64) := by
  refine ⟨fun y hy => mem_filter.mpr ⟨mem_univ _, z,h.1,h.2.2.1, mem_ball.mp hy⟩, ?_⟩
  intro y hy
  obtain ⟨_, w, hw, hwx, hwy⟩ := mem_filter.mp hy
  have hwz : dist z w ≤ 2 * min H D.r := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_min (by linarith [h.2.2.1, dist_comm w x, dist_triangle z x w])
      (by linarith [ds.diam z w h.1 hw, dist_nonneg (x := z) (y := w)])
  exact mem_ball.mpr ((dist_triangle _ w _).trans (add_le_add hwz hwy))

private theorem fine_prob (ds : D.Scales) (h : D.Witness x z H B)
    (hq : 0 < q) (fine : q ≤ 64*H) :
    pop z (q/64) * (((D.cloud x H q).card : ℝ)⁻¹ * (count (D.raw q) z (q/16))⁻¹) ≤
      D.rawProb x H q (D.raw q z) := by
  rw [rawProb, ite_eq_left fine]
  let f (y : X) := uniform (D.cloud x H q) y *
    uniform ((ball y (q/32)).image (D.raw q)) (D.raw q z)
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := ball z (q/64))
    (f := f) (fun _ => mul_nonneg (uniform_nn ..) (uniform_nn ..)))
  rw [pop, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  have hzy := mem_ball.mp hy
  have hm : D.raw q z ∈ (ball y (q/32)).image (D.raw q) :=
    mem_image_of_mem _ (mem_ball.mpr (by rw [dist_comm]; linarith))
  unfold f uniform
  rw [ite_eq_left ((cloud_bounds ds h).1 hy), ite_eq_left hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ (count (D.raw q) y (q/32))⁻¹
  rw [← one_div, ← one_div (count _ y _)]
  exact one_div_le_one_div_of_le (by
    have hc := count_one (D.raw q) y (show 0 ≤ q/32 by positivity)
    exact lt_of_lt_of_le zero_lt_one hc) (count_le _ (by linarith))

omit [MetricSpace X] [Fintype X] in
/-- Descending induction from the largest finer scale. -/
theorem scales_induction {P : ℝ → Prop} (hq : q ∈ D.Q)
    (step : ∀ t ∈ D.Q, (∀ u ∈ D.Q, t < u → P u) → P t) : P q := by
  suffices aux : ∀ s : Finset ℝ, ∀ t ∈ D.Q, (∀ u ∈ D.Q, t < u → u ∈ s) → P t from
    aux D.Q q hq fun _ hu _ => hu
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro t ht hs
    apply step t ht
    intro u hu htu
    apply ih (s.erase u) (erase_ssubset (hs u hu htu)) u hu
    exact fun v hv huv => mem_erase.mpr ⟨huv.ne', hs v hv (htu.trans huv)⟩

private theorem local_logs (h : D.Fits z H B) (hq : q ∈ D.Q) (fine : q ≤ 64*H) :
    q * (log (pop z (256*q)) - log (pop z (q/64))) ≤ B ∧
    q * log (count (D.raw q) z (q/16)) ≤ B := by
  have hp := D.positive q hq
  have hs := pop_one z (show 0 ≤ q/64 by positivity)
  have ht := pop_one z (show 0 ≤ 256*q by positivity)
  have hn := count_one (D.raw q) z (show 0 ≤ q/16 by positivity)
  have ha : 1 ≤ pop z (256*q) / pop z (q/64) :=
    (one_le_div (by linarith)).mpr (pop_le (by rw [dist_self]; linarith))
  have hu := log_bits ha
  rw [log_div (by linarith) (by linarith)] at hu
  have hb := h.2 q hq
  rw [price, ite_eq_left fine, growth] at hb
  have h₁ := (log_nonneg ha).trans (log_bits ha)
  have h₂ := (log_nonneg hn).trans (log_bits hn)
  constructor <;> refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) hb <;>
    linarith [log_bits hn]

/-- The overlap of the radii lets the next larger scale pay for the
rest of the log population ratio. The geometric factor is four. -/
theorem population_chain (ds : D.Scales) (h : D.Fits z H B) (hq : q ∈ D.Q)
    (fine : q ≤ 64*H) {M : ℝ} (hm : 0 < M) (hB : 0 ≤ B)
    (hs : M ≤ pop z (2 * min H D.r + q/64)) :
    q * (log M - log (pop z (q/64))) ≤ 2*B := by
  refine scales_induction (P := fun t => t ≤ 64*H →
    M ≤ pop z (2 * min H D.r + t/64) →
    t * (log M - log (pop z (t/64))) ≤ 2*B) hq ?_ fine hs
  · intro q hq ih fine hs
    have hp := D.positive q hq
    have hlocal := (local_logs h hq fine).1
    have rest : q * (log M - log (pop z (256*q))) ≤ B := by
      by_cases htop : 2 * min H D.r + q/64 ≤ 256*q
      · have hle : log M ≤ log (pop z (256*q)) := log_le_log hm (hs.trans (pop_le (by rw [dist_self]; linarith)))
        exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hle)).trans hB
      have hu := ds.next q hq (by linarith [min_le_right H D.r])
      have hi := ih _ hu (by linarith) (by linarith [min_le_left H D.r])
        (hs.trans (pop_le (by rw [dist_self]; linarith)))
      have le : log (pop z (4*q/64)) ≤ log (pop z (256*q)) :=
        log_le_log (lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity)))
          (pop_le (by rw [dist_self]; linarith))
      linarith [mul_le_mul_of_nonneg_left le hp.le]
    linarith

/-- Per-scale loss for the witness's raw name. -/
theorem raw_loss (ds : D.Scales) (h : D.Witness x z H B) (hq : q ∈ D.Q) (hB : 0 ≤ B) :
    0 < D.rawProb x H q (D.raw q z) ∧
    q * (-log (D.rawProb x H q (D.raw q z))) ≤ 3*B := by
  have hp := D.positive q hq
  by_cases fine : q ≤ 64*H
  · obtain ⟨sub,sup⟩ := cloud_bounds ds h
    have ha : 0 < pop z (q/64) := lt_of_lt_of_le zero_lt_one (pop_one _ (by positivity))
    have hb : 0 < ((D.cloud x H q).card : ℝ) :=
      ha.trans_le (Nat.cast_le.mpr (card_le_card sub))
    have hc : 0 < count (D.raw q) z (q/16) :=
      lt_of_lt_of_le zero_lt_one (count_one _ _ (by positivity))
    have lo := fine_prob ds h hp fine
    have pos := (mul_pos ha (mul_pos (inv_pos.mpr hb) (inv_pos.mpr hc)))
    refine ⟨pos.trans_le lo, ?_⟩
    have hl := log_le_log pos lo
    rw [log_mul ha.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_inv, log_inv] at hl
    have chain := population_chain ds h.2.2.2 hq fine hb hB
      (Nat.cast_le.mpr (card_le_card sup))
    linarith [mul_le_mul_of_nonneg_left hl hp.le, (local_logs h.2.2.2 hq fine).2]
  have hx := h.2.2.1
  have hH := dist_nonneg.trans hx
  have hm : D.raw q z ∈ (ball x H).image (D.raw q) :=
    mem_image_of_mem _ (mem_ball.mpr (by rwa [dist_comm]))
  have eq : D.rawProb x H q (D.raw q z) = (count (D.raw q) x H)⁻¹ := by
    simp [rawProb, fine, uniform, hm, count]
  have pos := lt_of_lt_of_le zero_lt_one (count_one (D.raw q) x hH)
  have hc := count_le (D.raw q) (show dist z x + H ≤ 4*H by linarith)
  have hl := (log_le_log pos hc).trans (log_bits (count_one _ _ (by positivity)))
  have hb := h.2.2.2.2 q hq
  rw [price, ite_eq_right fine] at hb
  rw [eq, log_inv, neg_neg]
  exact ⟨inv_pos.mpr pos, (mul_le_mul_of_nonneg_left hl hp.le).trans (by linarith)⟩

end CellData

end OnlineMetricMatching.PathAllocation
