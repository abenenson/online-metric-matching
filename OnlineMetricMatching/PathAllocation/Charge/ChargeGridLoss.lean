module

public import OnlineMetricMatching.PathAllocation.Charge.ChargeGridScales
public import OnlineMetricMatching.PathAllocation.Solver.Updates.LogSeries

/-!
# Logarithms in the sampled charge

The final ball alone gives an inverse polynomial lower bound on the
reference probability. Both logarithms can therefore use the same loop
count, independently of the tape, the mark and the destination.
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

open RowCharge (geometric uniform)

variable {k m n : ℕ} {R a b : ℝ}

private theorem lower_mul (ha : 1 / P k m ≤ a) (hb : 1 / P k n ≤ b) :
    1 / P k (m+n) ≤ a*b := by
  have hp := one_div_pos.mpr (pos k m)
  have hq := one_div_pos.mpr (pos k n)
  rw [P, pow_add, ← one_div_mul_one_div]
  exact mul_le_mul ha hb hq.le (hp.le.trans ha)

theorem geometric_tail {V : Type} (s : ℕ → Finset V) (j n : ℕ) (v : V) :
    (1/4:ℝ)^n * uniform (s (j+n)) v ≤ geometric s j n v := by
  induction n generalizing j with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, pow_succ', mul_assoc, show j+(n+1) = j+1+n by omega]
    refine le_add_of_nonneg_of_le ?_ (mul_le_mul_of_nonneg_left (ih (j+1)) (by norm_num))
    unfold uniform
    split <;> positivity

variable (hk : 1 ≤ k)
include hk

theorem last_bound : (4:ℝ)^last k ≤ P k 8 := by
  have h : 0 < k := hk
  have h₂ : (2:ℝ)^last k ≤ 2*(k:ℝ)^3 := by
    exact_mod_cast clog_two (show 1 ≤ k^3 by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hu := h₂.trans (mulP (constP hk (by norm_num : (2:ℝ) ≤ 2^1))
    (powP (k := k) 3) (by positivity))
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  exact mulP hu hu (by positivity)

theorem xi_bounds (hR : 1 / (k:ℝ) ≤ R) (hu : R ≤ (k:ℝ)^4) (u : B k) :
    1 / P k 42 ≤ xi (lo u) R ∧ xi (lo u) R ≤ 1 := by
  have hp := SampleRow.positive k R hk hR
  have hl := SampleMenu.lo_pos u
  obtain ⟨h₁,h₂⟩ := lo_bounds hk u
  refine ⟨?_, (RowCharge.xi_mem hl hp).2⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have h₃ : 1 / P k 18 ≤ R / lo u := by
    rw [div_eq_mul_one_div R]
    exact lower_mul ((one_div_le_one_div_of_le hk' (castP k)).trans hR)
      (one_div_le_one_div_of_le hl h₂)
  refine lower_mul (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 64)
    (constP hk (by norm_num : (64:ℝ) ≤ 2^6))) (n := 36) (le_min ?_ ?_)
  · exact div_le_div₀ (by positivity) h₁ hp
      (hu.trans ((powP (k := k) 4).trans (monoP k (by decide))))
  · rw [sq]
    exact lower_mul h₃ h₃

variable {X : Type} [Fintype X] [MetricSpace X]
    (D : SiteMetric X) (ω : Tape X (n+1))
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ))
    (hb : ∀ a b, D.dist a b ≤ k^2) (hc : Fintype.card X ≤ k)

include hd hb hc in
theorem reference_bounds (x y : X) (hR : 1 / (k:ℝ) ≤ R) (i : Fin (n+1)) :
    let q := referenceLaw (refinedHit D ω x R i) (last k) (D.refined ω i y)
    1 / P k 42 ≤ q ∧ q ≤ 1 := by
  rw [← SampleRow.refined_eq]
  let s := SampleRow.hit D ω x R i
  let v := (SampleTree.H D ω).node i.val y
  obtain ⟨hn,ht,_⟩ := SampleRow.ref_spec D ω k x R hd hb hk hR i
  refine ⟨?_, (single_le_sum (fun w _ ↦ hn w) (mem_univ v)).trans ht.le⟩
  have hv : v ∈ s (last k) := ReferenceCost.mem_names _ _
    (SampleRow.covers D k x R hd hb hk hR y)
  have hsize {V : Type} (f : X → V) (r : ℝ) :
      (ReferenceCost.names (dist x) f r).card ≤ k :=
    card_image_le.trans ((card_le_univ _).trans hc)
  have hcard : (s (last k)).card ≤ k := hsize _ _
  have hpos : 0 < ((s (last k)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (s (last k)).Nonempty from ⟨v,hv⟩)
  have hu : 1 / P k 1 ≤ uniform (s (last k)) v := by
    rw [uniform, ite_eq_left hv, ← one_div]
    exact one_div_le_one_div_of_le hpos ((Nat.cast_le.mpr hcard).trans (castP k))
  have hg : 1 / P k 9 ≤ geometric s 0 (last k) v := by
    refine le_trans ?_ (geometric_tail s 0 (last k) v)
    rw [zero_add, div_pow, one_pow]
    exact lower_mul (one_div_le_one_div_of_le (by positivity) (last_bound hk)) hu
  have hw : 1 / P k 1 ≤ 2 / 3 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (constP hk (by norm_num : (2:ℝ) ≤ 2^1))).trans (by norm_num)
  refine (one_div_le_one_div_of_le (pos k 10) (monoP k (by decide : 10 ≤ 42))).trans
    (le_add_of_nonneg_of_le ?_ (lower_mul hw hg))
  unfold uniform
  split <;> positivity

/-- Number of summands for each occurrence of a logarithm. -/
def terms (k : ℕ) := (k+1)^400

def loss (k : ℕ) (q : ℝ) := -LogSeries.lower q (terms k)

set_option exponentiation.threshold 400 in
omit hk in
theorem loss_bounds {q : ℝ} (hq : 1 / P k 42 ≤ q ∧ q ≤ 1) :
    RowCharge.loss q ≤ loss k q ∧ loss k q ≤ RowCharge.loss q + 1 / P k 200 ∧
    loss k q ≤ P k 42 := by
  have hp := pos k 42
  have hq' := (one_div_pos.mpr hp).trans_le hq.1
  obtain ⟨_,hu,_,hl,hw⟩ := LogSeries.bounds hp hq.1 (hq.2.trans (oneP ..)) (terms k)
  have he : P k 42 / ((terms k:ℝ)+1) ≤ 1 / P k 200 := by
    have hs : (k+1)^42 * (k+1)^200 ≤ terms k := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 42 + 200 ≤ 400)
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, P] using
      LogSeries.precision (by positivity) hs
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hq')
  rw [Real.log_inv] at ht
  have hi : q⁻¹ ≤ P k 42 := by
    rw [← one_div, div_le_iff₀ hq', mul_comm]
    exact (div_le_iff₀ hp).mp hq.1
  have hd := (div_le_one (pos k 200)).mpr (oneP k 200)
  unfold loss RowCharge.loss
  exact ⟨hl, by linarith, by linarith⟩

end OnlineMetricMatching.PathAllocation.ChargeGrid
