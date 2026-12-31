module

public import OnlineMetricMatching.RunningTime.UniformCoins.SharedTape

/-!
# Arithmetic indices for the common tape

A uniform stride bounds the level, growth class with cut bit,
guide index, center color and depth fields. The three disjoint ranges
fit a polynomial cache even at capacity one.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Layout
open Competition
variable {X : Type} {k t : ℕ} {N : Nets X} {B : Family k X}

def stride (k : ℕ) := 256*(k+1)

lemma space_needed (hk : 1 ≤ k) : 2 + 3 * stride k ^ 3 ≤ (k+1)^29 := by
  have he : 2^26 ≤ (k+1)^26 := Nat.pow_le_pow_left (by omega) _
  rw [show 29 = 3+26 by decide,pow_add,stride,mul_pow]
  have hp : 1 ≤ (k+1)^3 := Nat.one_le_pow _ _ (by omega)
  apply le_trans _ (Nat.mul_le_mul_left ((k+1)^3) he)
  norm_num
  omega

lemma dimensions (hk : 1 ≤ k) :
    L k + 1 < stride k ∧ 2 * (classes k).card ≤ stride k ∧ k < stride k := by
  have ha := K_upper hk
  unfold Scales.K at ha
  have hs := Real.log_le_sub_one_of_pos (show (0:ℝ) < k by exact_mod_cast hk)
  have hl : (L k : ℝ) + 1 < 256*(k+1 : ℝ) := by linarith [L_bound hk]
  have hc : 2 * ((classes k).card : ℝ) ≤ 256*(k+1 : ℝ) := by
    linarith [classes_bound k,Real.log_le_sub_one_of_pos (K_pos k)]
  unfold stride
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hc,by omega⟩

lemma level_lt (hk : 1 ≤ k) (a : ↥(levels k)) : a.val + 1 < stride k := by
  have ha := mem_range.mp a.property
  exact lt_of_le_of_lt ha (dimensions hk).1

lemma guide_lt (hk : 1 ≤ k) (a : ↥(SegmentGuides.guides k)) : a.val < stride k := by
  have ha := (mem_Icc.mp a.property).2
  have hb : ⌈(L k : ℝ) / m k⌉₊ ≤ L k := by
    rw [Nat.ceil_le]
    exact div_le_self (by positivity) (m_ge k)
  have := (dimensions hk).1
  omega

def groupTag (a : ↥(classes k) × Bool) := 2 * a.1.val + a.2.toNat

lemma groupTag_lt (hk : 1 ≤ k) (a : ↥(classes k) × Bool) : groupTag a < stride k := by
  have h : a.1.val < (classes k).card := by
    unfold classes
    rw [card_range]
    exact mem_range.mp a.1.property
  have := (dimensions hk).2.1
  have hb := Bool.toNat_le a.2
  unfold groupTag
  omega

lemma groupTag_inj : Injective (groupTag (k := k)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [groupTag] at h ⊢ <;> omega

def privateTag : Option ↥(levels k) → ℕ
  | none => 0
  | some a => a.val+1

lemma privateTag_lt (hk : 1 ≤ k) (a : Option ↥(levels k)) : privateTag a < stride k := by
  cases a
  · exact lt_of_le_of_lt (Nat.zero_le _) (dimensions hk).1
  exact level_lt hk _

lemma privateTag_inj : Injective (privateTag (k := k)) := by
  rintro (_|a) (_|b) h <;> simp [privateTag] at h ⊢
  exact h

lemma pack_lt {d i j a : ℕ} (hi : i < a) (hj : j < d) : i*d+j < a*d := by
  have hh := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at hh
  omega

lemma pack_inj {d i j i' j' : ℕ} (hj : j < d) (hj' : j' < d) (he : i*d+j = i'*d+j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with h|h|h
  · have := pack_lt h hj
    omega
  · subst i'
    exact ⟨rfl,by omega⟩
  have := pack_lt h hj'
  omega

end Layout

end OnlineMetricMatching.RunningTime
