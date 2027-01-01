module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LogSeriesBits

/-!
# A fixed denominator for a finite family

`OnGrid` bounds the signed numerator alone. This lets the denominator stay
fixed when the numerator bound increases by one bit at an addition.
`commonGrid` multiplies one witness denominator per distinct family member.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset

/-- A signed numerator of at most the indicated magnitude on denominator q. -/
def OnGrid (q L : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℤ, |a| ≤ 2 ^ L ∧ (q : ℝ) * x = (a : ℝ)

namespace OnGrid
variable {q r L M j : ℕ} {x y : ℝ}

theorem mono (h : OnGrid q L x) (hl : L ≤ M) : OnGrid q M x := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha.trans (pow_le_pow_right₀ (by norm_num) hl), he⟩

theorem zero : OnGrid q L 0 := ⟨0, by simp⟩

theorem one (hq : q ≤ 2 ^ L) : OnGrid q L 1 := by
  refine ⟨q, ?_, by simp⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hq

theorem add (h : OnGrid q L x) (g : OnGrid q L y) : OnGrid q (L + 1) (x + y) := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, hf⟩ := g
  refine ⟨a + b, ?_, by rw [mul_add, he, hf, Int.cast_add]⟩
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem sub (h : OnGrid q L x) (g : OnGrid q L y) : OnGrid q (L + 1) (x - y) := by
  obtain ⟨b, hb, hf⟩ := g
  rw [sub_eq_add_neg]
  exact h.add ⟨-b, by rwa [abs_neg], by rw [mul_neg, hf, Int.cast_neg]⟩

theorem fits (h : OnGrid q L x) (hp : 1 ≤ q) (hq : q ≤ 2 ^ L) : Fits L x := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, q, by omega, ha, by exact_mod_cast hq, ?_⟩
  rw [Int.cast_natCast, eq_div_iff (by positivity), mul_comm]
  exact he

theorem natCast (hq : q ≤ 2 ^ L) (hj : j ≤ 2 ^ M) : OnGrid q (L + M) (j : ℝ) := by
  refine ⟨↑(q * j), ?_, by simp⟩
  rw [abs_of_nonneg (by positivity), pow_add]
  exact_mod_cast Nat.mul_le_mul hq hj

theorem mulDen (h : OnGrid q L x) (hr : r ≤ 2 ^ M) : OnGrid (q * r) (L + M) x := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a * r, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r), pow_add]
    exact mul_le_mul ha (by exact_mod_cast hr) (by positivity) (by positivity)
  · rw [Nat.cast_mul, mul_right_comm, he, Int.cast_mul, Int.cast_natCast]

end OnGrid

/-- Each insertion scales the old numerators by the new denominator and
the new numerator by the old denominator. Both cost the same total width. -/
theorem commonGrid {b : ℕ} (s : Finset ℝ) (h : ∀ x ∈ s, Fits b x) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ (s.card * b) ∧ ∀ x ∈ s, OnGrid q (s.card * b) x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨q, hp, hq, hg⟩ := ih fun y hy ↦ h y (mem_insert_of_mem hy)
    obtain ⟨a, d, hd, ha, hu, he⟩ := h x (mem_insert_self _ _)
    have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hb : d.toNat ≤ 2 ^ b := by exact_mod_cast (hd'.le.trans hu)
    have gx : OnGrid d.toNat b x := by
      refine ⟨a, ha, ?_⟩
      rw [he, ← Int.cast_natCast, hd', mul_div_cancel₀ _ (by positivity)]
    rw [card_insert_of_notMem hx, Nat.succ_mul]
    refine ⟨q * d.toNat, Nat.mul_pos hp (by omega), ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul hq hb
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [Nat.mul_comm q, Nat.add_comm]
      exact gx.mulDen hq
    exact (hg y hy).mulDen hb

end OnlineMetricMatching.PathAllocation
