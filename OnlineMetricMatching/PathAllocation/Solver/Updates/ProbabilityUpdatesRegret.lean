module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Multiplicative updates on a product of simplexes

`regret` compares the normalized trajectory with every fixed product point.
In one block the potential is the comparator average of the log ratio of
total weight to individual weight. Only the initial potential costs dimension.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Updates

open Finset Real

variable {A B : Type} {I : B → Type}

/-- Probability mass on a finite type. -/
def IsProb [Fintype A] (p : A → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Arrays indexed by blocks and their respective coordinates. -/
abbrev Point (I : B → Type) := (b : B) → I b → ℝ

/-- Each block carries unit mass. -/
def IsPoint [∀ b, Fintype (I b)] (u : Point I) : Prop := ∀ b, IsProb (u b)

/-- One block's normalized weights. -/
def normalize [Fintype A] (w : A → ℝ) (i : A) : ℝ := w i / ∑ k, w k

theorem normalize_prob [Fintype A] [Nonempty A] {w : A → ℝ} (hw : ∀ i, 0 < w i) :
    IsProb (normalize w) := by
  have ht := sum_pos (fun i (_ : i ∈ (univ : Finset A)) ↦ hw i) univ_nonempty
  exact ⟨fun i ↦ (div_pos (hw i) ht).le, by
    unfold normalize
    rw [← sum_div, div_self ht.ne']⟩

private theorem log_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ log (1 + x) := by
  let f := fun t : ℝ ↦ log (1 + t) - t + t ^ 2
  have hd (t : ℝ) (ht : -(1 / 2) ≤ t) :
      HasDerivAt f (1 / (1 + t) - 1 + 2 * t) t := by
    have h := ((hasDerivAt_id' t).const_add 1).log (by dsimp; linarith)
    simpa [f] using! (h.sub (hasDerivAt_id' t)).add ((hasDerivAt_id' t).pow 2)
  have hm : AntitoneOn f (Set.Icc (-(1 / 2)) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht).1).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht', ht0⟩ := interior_subset ht
    have hp : 0 < 1 + t := by linarith
    field_simp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht0 (show 0 ≤ 1 + 2 * t by linarith)]
  obtain ⟨hl, _⟩ := abs_le.mp hx
  rcases le_total 0 x with h | h
  · have h' := one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
    refine le_trans ?_ h'
    have hp : 0 < 1 + x := by linarith
    field_simp
    nlinarith [pow_nonneg h 3]
  · have h' := hm ⟨hl, h⟩ ⟨by norm_num, le_rfl⟩ h
    simp [f] at h'
    linarith

section Block

variable [Fintype A] [Nonempty A] {η G : ℝ} {w g : ℕ → A → ℝ}

omit [Fintype A] [Nonempty A] in
theorem positive_weights (hη : 0 < η) (hstep : η * G ≤ 1 / 2)
    (hg : ∀ j i, |g j i| ≤ G) (init : ∀ i, w 0 i = 1)
    (step : ∀ j i, w (j+1) i = w j i * (1 + η * g j i)) (j : ℕ) (i : A) :
    0 < w j i := by
  induction j with
  | zero => rw [init]; exact one_pos
  | succ j ih =>
    rw [step]
    apply mul_pos ih
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hg j i)).1 hη.le
    linarith

private theorem total_growth {w v g : A → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (step : ∀ i, v i = w i * (1 + η * g i)) :
    log (∑ i, v i) - log (∑ i, w i) ≤ η * ∑ i, g i * normalize w i := by
  have ht := sum_pos (fun i (_ : i ∈ univ) ↦ hw i) univ_nonempty
  have hs := sum_pos (fun i (_ : i ∈ univ) ↦ hv i) univ_nonempty
  rw [← log_div hs.ne' ht.ne']
  refine (log_le_sub_one_of_pos (div_pos hs ht)).trans (le_of_eq ?_)
  have he : ∑ i, v i = ∑ i, w i + η * ∑ i, g i * w i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [step]; ring
  simp only [normalize, ← mul_div_assoc, ← sum_div, he]
  field_simp
  ring

private theorem block_regret (hη : 0 < η) (hstep : η * G ≤ 1 / 2)
    (hg : ∀ j i, |g j i| ≤ G) (init : ∀ i, w 0 i = 1)
    (step : ∀ j i, w (j+1) i = w j i * (1 + η * g j i))
    (T : ℕ) {p : A → ℝ} (hp : IsProb p) :
    η * ∑ j ∈ range T, ∑ i, g j i * (p i - normalize (w j) i) ≤
      Fintype.card A + (T : ℝ) * (η * G) ^ 2 := by
  have hw := positive_weights hη hstep hg init step
  let m := fun j ↦ ∑ i, g j i * normalize (w j) i
  have total : log (∑ i, w T i) ≤ Fintype.card A + η * ∑ j ∈ range T, m j := by
    have h := sum_le_sum (s := range T) fun j _ ↦
      total_growth (hw j) (hw (j+1)) (step j)
    rw [sum_range_sub (fun j ↦ log (∑ i, w j i)), ← mul_sum] at h
    have he : ∑ i, w 0 i = (Fintype.card A : ℝ) := by simp [init]
    rw [he] at h
    unfold m
    linarith [log_le_self (show 0 ≤ (Fintype.card A : ℝ) by positivity)]
  have each (i : A) : η * ∑ j ∈ range T, g j i ≤
      Fintype.card A + η * ∑ j ∈ range T, m j + T * (η * G) ^ 2 := by
    have low (j : ℕ) : η * g j i - (η * G) ^ 2 ≤
        log (w (j+1) i) - log (w j i) := by
      have ha : |η * g j i| ≤ η * G := by
        rw [abs_mul, abs_of_pos hη]
        exact mul_le_mul_of_nonneg_left (hg j i) hη.le
      have hb := ha.trans hstep
      have hf : 0 < 1 + η * g j i := by linarith [(abs_le.mp hb).1]
      rw [step, log_mul (hw j i).ne' hf.ne', add_sub_cancel_left]
      exact (sub_le_sub_left (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2) _).trans
        (log_lower hb)
    have h := sum_le_sum (s := range T) fun j _ ↦ low j
    rw [sum_range_sub (fun j ↦ log (w j i)), init, log_one, sub_zero,
      sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
    have hle := single_le_sum (s := univ) (f := w T) (fun k _ ↦ (hw T k).le) (mem_univ i)
    exact sub_le_iff_le_add.mp (h.trans ((log_le_log (hw T i) hle).trans total))
  have h := sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_left (each i) (hp.1 i)
  rw [← sum_mul, hp.2, one_mul] at h
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_comm, sub_le_iff_le_add]
  calc
    _ = ∑ i, p i * (η * ∑ j ∈ range T, g j i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_mul]
      ring
    _ ≤ _ := h.trans_eq (by unfold m; ring)

end Block

variable [Fintype B] [∀ b, Fintype (I b)]

/-- Linear gain against a fixed point, summed over the blocks. -/
def gain (g u v : Point I) : ℝ := ∑ b, ∑ i, g b i * (u b i - v b i)

/-- The scaled regret bound applies to any trajectory satisfying the recurrence.
The dimension term counts all entries across the blocks. -/
theorem regret [∀ b, Nonempty (I b)] {η G : ℝ} {w g : ℕ → Point I}
    (hη : 0 < η) (hstep : η * G ≤ 1 / 2)
    (hg : ∀ j b i, |g j b i| ≤ G) (init : ∀ b i, w 0 b i = 1)
    (step : ∀ j b i, w (j+1) b i = w j b i * (1 + η * g j b i))
    (T : ℕ) {u : Point I} (hu : IsPoint u) :
    η * ∑ j ∈ range T, gain (g j) u (fun b ↦ normalize (w j b)) ≤
      (∑ b, (Fintype.card (I b) : ℝ)) + Fintype.card B * (T * (η * G) ^ 2) := by
  have h := sum_le_sum (s := univ) fun b _ ↦
    block_regret (w := fun j ↦ w j b) (g := fun j ↦ g j b)
      hη hstep (fun j ↦ hg j b) (init b) (fun j ↦ step j b) T (hu b)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  unfold gain
  rw [sum_comm]
  exact h

/-- The two numerical choices charge at most one tolerance each. -/
theorem regret_le [∀ b, Nonempty (I b)] {η G τ : ℝ} {w g : ℕ → Point I}
    (hη : 0 < η) (hstep : η * G ≤ 1 / 2)
    (hg : ∀ j b i, |g j b i| ≤ G) (init : ∀ b i, w 0 b i = 1)
    (step : ∀ j b i, w (j+1) b i = w j b i * (1 + η * g j b i))
    {T : ℕ} (hT : (∑ b, (Fintype.card (I b) : ℝ)) ≤ η * T * τ)
    (hG : Fintype.card B * η * G ^ 2 ≤ τ) {u : Point I} (hu : IsPoint u) :
    ∑ j ∈ range T, gain (g j) u (fun b ↦ normalize (w j b)) ≤ T * (2 * τ) := by
  apply le_of_mul_le_mul_left _ hη
  refine (regret hη hstep hg init step T hu).trans ?_
  have h := mul_le_mul_of_nonneg_left hG (show 0 ≤ η * T by positivity)
  linarith only [hT, h]

end OnlineMetricMatching.PathAllocation.Updates
