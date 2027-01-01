module

public import OnlineMetricMatching.PathAllocation.Coverage.Coverage
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Length of an initial segment and local counting budgets -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {E V X C : Type} [MetricSpace X] {G : Network E V} {a b : V} {p : Finset E}

namespace Network

def len (G : Network E V) (loc : V → X) (e : E) :=
  dist (loc (G.src e)) (loc (G.dst e))

theorem Trail.bounds (tr : G.Trail a p b) (loc : V → X) :
    dist (loc a) (loc b) ≤ ∑ e ∈ p, G.len loc e ∧
    ∀ e ∈ p, dist (loc a) (loc (G.src e)) + G.len loc e ≤ ∑ i ∈ p, G.len loc i := by
  induction tr with
  | stop => simp
  | @step i t b _ hf _ ih =>
    rw [sum_insert hf]
    refine ⟨(dist_triangle _ (loc (G.dst i)) _).trans (add_le_add le_rfl ih.1), ?_⟩
    intro e he
    rcases mem_insert.mp he with rfl | he
    · simp only [dist_self, zero_add]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => dist_nonneg)
    have h := ih.2 e he
    unfold len at *
    linarith [dist_triangle (loc (G.src i)) (loc (G.dst i)) (loc (G.src e))]

/-- Stop collecting credit as soon as the accumulated length reaches T.
An overshooting last step only has to pay the truncated length. -/
theorem Trail.collect (tr : G.Trail a p b) (loc : V → X) (z : X) (T : ℝ)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (ht : 0 < T)
    (pay : ∀ e ∈ p, dist z (loc (G.src e)) < T → min T (G.len loc e) ≤ T * c e)
    (hstart : loc a = z) (hl : T ≤ ∑ e ∈ p, G.len loc e) :
    1 ≤ ∑ e ∈ p, c e := by
  suffices main : ∀ u : ℝ, dist z (loc a) + u ≤ T → u ≤ ∑ e ∈ p, G.len loc e →
      u ≤ T * ∑ e ∈ p, c e by
    exact (mul_le_mul_iff_right₀ ht).mp (by simpa using main T (by simp [hstart]) hl)
  clear hstart hl
  induction tr with
  | stop => simp
  | @step i t b _ hf _ ih =>
    intro u hu h
    rw [sum_insert hf] at h ⊢
    have hn := mul_nonneg ht.le (sum_nonneg (s := t) fun e _ => hc e)
    rw [mul_add]
    by_cases h0 : u ≤ 0
    · exact h0.trans (add_nonneg (mul_nonneg ht.le (hc i)) hn)
    have hi := pay i (mem_insert_self ..) (by linarith)
    by_cases hd : u ≤ G.len loc i
    · exact (le_min (by linarith [dist_nonneg (x := z) (y := loc (G.src i))]) hd).trans
        (hi.trans (le_add_of_nonneg_right hn))
    have hlt : G.len loc i ≤ T := by
      linarith [dist_nonneg (x := z) (y := loc (G.src i))]
    rw [min_eq_right hlt] at hi
    have hrest := ih (fun e he => pay e (mem_insert_of_mem he)) (u - G.len loc i)
      (by unfold len; linarith [dist_triangle z (loc (G.src i)) (loc (G.dst i))]) (by linarith)
    linarith

end Network

variable [Fintype X]

def ball (x : X) (s : ℝ) : Finset X := univ.filter fun y => dist x y ≤ s

@[simp] theorem mem_ball {x y : X} {s : ℝ} : y ∈ ball x s ↔ dist x y ≤ s := by simp [ball]

theorem ball_sub {x y : X} {s t : ℝ} (h : dist x y + s ≤ t) :
    ball y s ⊆ ball x t := by
  intro z hz
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle x y z]

def pop (x : X) (s : ℝ) : ℝ := (ball x s).card

def count (raw : X → C) (x : X) (s : ℝ) : ℝ := ((ball x s).image raw).card

theorem pop_le {x y : X} {s t : ℝ} (h : dist x y + s ≤ t) : pop y s ≤ pop x t :=
  Nat.cast_le.mpr (card_le_card (ball_sub h))

theorem count_le (raw : X → C) {x y : X} {s t : ℝ} (h : dist x y + s ≤ t) :
    count raw y s ≤ count raw x t :=
  Nat.cast_le.mpr (card_le_card (image_mono raw (ball_sub h)))

theorem pop_one (x : X) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ pop x s := by
  unfold pop
  exact_mod_cast (card_pos.mpr (show (ball x s).Nonempty from ⟨x, by simp [hs]⟩))

theorem count_one (raw : X → C) (x : X) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ count raw x s := by
  unfold count
  exact_mod_cast (card_pos.mpr (show ((ball x s).image raw).Nonempty from
    ⟨raw x, mem_image_of_mem _ (by simp [hs])⟩))

def bits (u : ℝ) : ℝ := ⌈Real.log u / Real.log 2⌉

theorem bits_mono {u v : ℝ} (hu : 0 < u) (h : u ≤ v) : bits u ≤ bits v :=
  Int.cast_le.mpr (Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log hu h)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le))

theorem log_bits {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ bits u := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact le_trans (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)) |>.mpr
    (mul_le_of_le_one_right (Real.log_nonneg hu) (by linarith))) (Int.le_ceil _)

def growth (raw : X → C) (z : X) (q : ℝ) :=
  1 + bits (pop z (256*q) / pop z (q/64)) + bits (count raw z (q/16))

def nearBudget (raw : X → C) (K q a : ℝ) (x : X) :=
  if a < q/256 then
    q * (1 + bits (pop x (512*q) / pop x (q/512)) + bits (count raw x (q/8)))
  else 4*K*q

theorem near_dominates (raw : X → C) {K q a : ℝ} {x z : X}
    (hq : 0 < q) (hk : 1 ≤ K) (hn : bits (Fintype.card X) ≤ K)
    (hx : dist z x < q/256 + 2*a) : q * growth raw z q ≤ nearBudget raw K q a x := by
  have hp := pop_one z (show 0 ≤ q/64 by positivity)
  have hb := pop_one z (show 0 ≤ 256*q by positivity)
  have hc := count_one raw z (show 0 ≤ q/16 by positivity)
  have hpos : 0 < pop z (256*q) / pop z (q/64) := div_pos (by linarith) (by linarith)
  unfold nearBudget growth
  split
  · have hd : dist x z < 3*q/256 := by rw [dist_comm]; linarith
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (bits_mono hpos ?_)) (bits_mono (by linarith) (count_le _ (by linarith)))) hq.le
    apply div_le_div₀
    · linarith [pop_one x (show 0 ≤ 512*q by positivity)]
    · exact pop_le (by linarith)
    · linarith [pop_one x (show 0 ≤ q/512 by positivity)]
    exact pop_le (by linarith [dist_comm x z])
  · have hu : pop z (256*q) ≤ Fintype.card X := Nat.cast_le.mpr (card_le_univ _)
    have hv : count raw z (q/16) ≤ Fintype.card X :=
      Nat.cast_le.mpr (card_image_le.trans (card_le_univ _))
    have h₁ := (bits_mono hpos ((div_le_self (by linarith) hp).trans hu)).trans hn
    have h₂ := (bits_mono (by linarith : 0 < count raw z (q/16)) hv).trans hn
    rw [mul_comm (4*K)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le

end OnlineMetricMatching.PathAllocation
