module

public import OnlineMetricMatching.PathAllocation.Hierarchy.HierarchyGeometry
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.Perm.Fin

/-! Dyadic categorical sampling and addition of errors under independent products. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FiniteCoins
open Finset
open scoped BigOperators

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {M ε δ : ℝ} {f : A → B} {g : C → D}

/-- One-sided error for every bounded observable. -/
def Bound (M ε : ℝ) (f : A → B) : Prop :=
  ∀ F : B → ℝ, (∀ b, 0 ≤ F b) → (∀ b, F b ≤ M) →
    (𝔼 a, F (f a)) ≤ (𝔼 b, F b) + ε

theorem Bound.reindex (h : Bound M ε f) (e : C ≃ A) (d : B ≃ D) :
    Bound M ε (fun c => d (f (e c))) := by
  intro F lo hi
  rw [Fintype.expect_equiv e (fun c => F (d (f (e c)))) (fun a => F (d (f a))) (fun _ => rfl),
    ← Fintype.expect_equiv d (fun b => F (d b)) F (fun _ => rfl)]
  exact h _ (fun b => lo _) (fun b => hi _)

theorem Bound.prod [Nonempty A] [Nonempty D] (h : Bound M ε f) (h' : Bound M δ g) :
    Bound M (ε + δ) (fun p : A × C => (f p.1, g p.2)) := by
  intro F lo hi
  rw [show (univ : Finset (A × C)) = univ ×ˢ univ from rfl, expect_product,
    show (univ : Finset (B × D)) = univ ×ˢ univ from rfl, expect_product]
  refine le_trans (expect_le_expect fun a _ =>
    h' (fun d => F (f a, d)) (fun _ => lo _) (fun _ => hi _)) ?_
  rw [expect_add_distrib, expect_const univ_nonempty, ← add_assoc]
  exact add_le_add_left (h (fun b => 𝔼 d, F (b, d))
    (fun _ => expect_nonneg fun _ _ => lo _)
    (fun _ => expect_le univ_nonempty fun _ _ => hi _)) _

theorem Bound.pi {n : ℕ} {α β : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, Nonempty (α i)] [∀ i, Nonempty (β i)] (p : ∀ i, α i → β i)
    (h : ∀ i, Bound M ε (p i)) :
    Bound M (n * ε) (fun a : ∀ i, α i => fun i => p i (a i)) := by
  induction n with
  | zero =>
    intro F _ _
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact (Fintype.expect_equiv (Equiv.ofUnique (∀ i, α i) (∀ i, β i))
      _ F (fun _ => congrArg F (Subsingleton.elim _ _))).le
  | succ n ih =>
    have ht := ih (α := fun i => α i.succ) (β := fun i => β i.succ)
      (fun i => p i.succ) (fun i => h i.succ)
    have hp := ((h 0).prod ht).reindex (Fin.consEquiv α).symm (Fin.consEquiv β)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    convert hp using 1
    funext a i
    cases i using Fin.cases <;> simp [Fin.consEquiv, Fin.tail]

/-- Cut between bins j-1 and j at the first word w satisfying jD ≤ wm. -/
def bin {m d : ℕ} (hm : 0 < m) (w : Fin d) : Fin m :=
  ⟨w.val * m / d, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt w.isLt)).mpr
    (by rw [Nat.mul_comm m]; exact Nat.mul_lt_mul_of_pos_right w.isLt hm)⟩

theorem bin_lt {m d : ℕ} (hm : 0 < m) (w : Fin d) (j : ℕ) :
    (bin hm w).val < j ↔ w.val * m < j * d :=
  Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt w.isLt)

private theorem fiber {m d : ℕ} (hm : 0 < m) (j : Fin m) :
    #{w : Fin d | bin hm w = j} ≤ d / m + 1 := by
  let s := univ.filter fun w : Fin d => bin hm w = j
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : bin hm a = j := (mem_filter.mp (min'_mem s hs)).2
    have hl : j.val * d ≤ a.val * m := by
      rw [← ha]
      exact Nat.div_mul_le_self _ _
    have sub : s.image Fin.val ⊆ Icc a.val (a.val + d / m) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      have hwj : bin hm w = j := (mem_filter.mp hw).2
      have hu := (bin_lt hm w (j.val + 1)).mp (by rw [hwj]; omega)
      rw [Nat.add_mul, one_mul] at hu
      have hsub : w.val - a.val ≤ d / m := by
        rw [Nat.le_div_iff_mul_le hm, Nat.sub_mul]
        omega
      exact mem_Icc.mpr ⟨min'_le s _ hw, by omega⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hc
    change s.card ≤ _
    exact hc.trans (by simp [Nat.add_assoc])
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)).le.trans (Nat.zero_le _)

theorem bin_bound {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    Bound M (m * M / d) (bin (d := d) hm) := by
  intro F lo hi
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, Fintype.card_fin, ← sum_fiberwise' univ (bin hm) F]
  have h : (∑ j : Fin m, ∑ _w : Fin d with bin hm _w = j, F j) ≤
      ∑ j : Fin m, ((d : ℝ) / m * F j + M) := by
    apply sum_le_sum
    intro j _
    rw [sum_const, nsmul_eq_mul]
    have hq : (↑(d / m) : ℝ) ≤ d / (m : ℝ) := by
      rw [le_div_iff₀ hm']
      exact_mod_cast Nat.div_mul_le_self d m
    have hc : (↑(#{w : Fin d | bin hm w = j}) : ℝ) ≤ (d : ℝ) / m + 1 :=
      le_trans (by exact_mod_cast fiber (d := d) hm j) (add_le_add_left hq 1)
    refine (mul_le_mul_of_nonneg_right hc (lo j)).trans ?_
    rw [add_mul, one_mul]
    gcongr
    exact hi j
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (div_le_div_of_nonneg_right h hd'.le).trans_eq ?_
  field_simp

end OnlineMetricMatching.PathAllocation.FiniteCoins
