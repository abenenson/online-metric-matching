module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoinsDraws
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoinsTape
public import OnlineMetricMatching.RunningTime.UniformCoins.TapeIndices

/-! Two independent hierarchy and row draws from the machine cache.
The expectation bound is for any joint cost, so the second input to the
online rule may depend on the first run. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FiniteCoins
open RunningTime.Layout
open scoped BigOperators

variable {k n N T : ℕ} {X : Type}

/-- The standard hierarchy uses levels zero through the top level inclusive. -/
theorem levels_le (hk : 0 < k) : topLevel k + 1 ≤ 3 * k := by
  have h : topLevel k ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ' 4]
    apply Nat.mul_le_mul (by decide : 2 ≤ 4)
    rw [show 4 = 2^2 by rfl, ← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  omega

/-- Level zero in the address is reserved for the ensemble index. At level
i+1, slot zero holds the radius and slot j+1 the j-th permutation digit. -/
def fields : RunBit k n N → ℕ × ℕ × ℕ
  | .inl b => (0, 0, b.val)
  | .inr ⟨i, .inl b⟩ => (i.val+1, 0, b.val)
  | .inr ⟨i, .inr (j,b)⟩ => (i.val+1, j.val+1, b.val)

theorem fields_injective : Function.Injective (fields (k := k) (n := n) (N := N)) := by
  rintro (b|⟨i,u⟩) (c|⟨j,v⟩) h
  · simp [fields] at h
    rw [Fin.ext h]
  · cases v <;> simp [fields] at h
  · cases u <;> simp [fields] at h
  · have e : i = j := by
      cases u <;> cases v <;> simp [fields] at h <;> exact Fin.ext h.1
    subst j
    rcases u with b|⟨q,b⟩ <;> rcases v with c|⟨r,c⟩ <;> simp [fields] at h ⊢
    · exact Fin.ext h
    · exact ⟨Fin.ext h.1, Fin.ext h.2⟩

theorem fields_lt (hn : n ≤ k) (hN : N ≤ 3*k) (a : RunBit k n N) :
    (fields a).1 < stride k ∧ (fields a).2.1 < stride k ∧ (fields a).2.2 < stride k := by
  have := width_le k
  rcases a with b|⟨i,b|⟨j,b⟩⟩ <;> simp only [fields, stride] <;> omega

/-- Row-major arithmetic address. Runs use disjoint cubes of side stride k. -/
def offset (a : Address k n N) : ℕ :=
  ((a.1.val * stride k + (fields a.2).1) * stride k + (fields a.2).2.1) *
    stride k + (fields a.2).2.2

def layout (hk : 0 < k) (hn : n ≤ k) (hN : N ≤ 3*k) (ht : (k+1)^29 ≤ T) :
    Address k n N ↪ Fin T where
  toFun a := ⟨offset a, by
    obtain ⟨h1,h2,h3⟩ := fields_lt hn hN a.2
    have h := pack_lt (pack_lt (pack_lt a.1.isLt h1) h2) h3
    rw [mul_assoc, mul_assoc, ← pow_two, ← pow_succ'] at h
    refine h.trans_le ?_
    change 2 * stride k ^ 3 ≤ T
    have := space_needed hk
    omega⟩
  inj' := by
    rintro ⟨r,a⟩ ⟨s,b⟩ h
    obtain ⟨ha1,ha2,ha3⟩ := fields_lt hn hN a
    obtain ⟨hb1,hb2,hb3⟩ := fields_lt hn hN b
    obtain ⟨h,h3⟩ := pack_inj ha3 hb3 (congrArg Fin.val h)
    obtain ⟨h,h2⟩ := pack_inj ha2 hb2 h
    obtain ⟨h,h1⟩ := pack_inj ha1 hb1 h
    exact Prod.ext (Fin.ext h) (fields_injective (Prod.ext h1 (Prod.ext h2 h3)))

theorem error_le (hk : 0 < k) (hn : n ≤ k) (hN : N ≤ 3*k) :
    2 * (perDraw k + N * (n * perDraw k)) ≤ 8 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (N : ℝ) * n ≤ 3 * (k : ℝ)^2 := by
    rw [sq, ← mul_assoc]
    exact_mod_cast Nat.mul_le_mul hN hn
  unfold perDraw
  field_simp
  linarith [one_le_pow₀ h1 (n := 17),
    pow_le_pow_right₀ h1 (by decide : 2 ≤ 17)]

variable (hk : 0 < k) (hn : n ≤ k) (hN : N ≤ 3*k) (ht : (k+1)^29 ≤ T)
    (sites : Fin n ≃ X)

def draw (ω : RunningTime.Tape T) : Fin 2 → Input X k N :=
  sample hk sites (bits (layout hk hn hN ht) ω)

theorem observable {Y S : Type} [Fintype S] (G : (Fin 2 → Input X k N) → Rule Y S) :
    RunningTime.ObservableRule (fun ω => G (draw hk hn hN ht sites ω)) :=
  bits_observable (layout hk hn hN ht) (fun w => G (sample hk sites w))

open MeasureTheory in
theorem integral_le [Fintype X] [DecidableEq X] (F : (Fin 2 → Input X k N) → ℝ)
    (lo : ∀ x, 0 ≤ F x) (hi : ∀ x, F x ≤ (k : ℝ)^3) :
    (∫ ω, F (draw hk hn hN ht sites ω) ∂RunningTime.tapeLaw T) ≤ (𝔼 x, F x) + 8 := by
  unfold draw
  rw [bits_integral (layout hk hn hN ht) (fun w => F (sample hk sites w))]
  exact (sample_bound hk hn sites F lo hi).trans (add_le_add_right (error_le hk hn hN) _)

private theorem pair_mean {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B × B)
    (F : B → B → ℝ) :
    (𝔼 a, F (e a).1 (e a).2) = 𝔼 x, 𝔼 y, F x y := by
  rw [Fintype.expect_equiv e (fun a => F (e a).1 (e a).2) (fun p => F p.1 p.2)
    (fun _ => rfl)]
  exact Finset.expect_product' Finset.univ Finset.univ F

open MeasureTheory in
/-- The two implemented runs are independent even before comparing with
the ideal law. The inner average can use the entire first transcript. -/
theorem independent_runs (F : Input X k N → Input X k N → ℝ) :
    (∫ ω, F (draw hk hn hN ht sites ω 0) (draw hk hn hN ht sites ω 1)
      ∂RunningTime.tapeLaw T) =
      𝔼 u, 𝔼 v, F (run hk sites u) (run hk sites v) := by
  unfold draw
  rw [bits_integral (layout hk hn hN ht)
    (fun w => F (sample hk sites w 0) (sample hk sites w 1))]
  exact pair_mean ((Equiv.curry (Fin 2) (RunBit k n N) (Fin 2)).trans (finTwoArrowEquiv _))
    (fun u v => F (run hk sites u) (run hk sites v))

open MeasureTheory in
/-- Compare directly with conditioning on the first ideal run. -/
theorem iterated_le [Fintype X] [DecidableEq X] (F : Input X k N → Input X k N → ℝ)
    (lo : ∀ x y, 0 ≤ F x y) (hi : ∀ x y, F x y ≤ (k : ℝ)^3) :
    (∫ ω, F (draw hk hn hN ht sites ω 0) (draw hk hn hN ht sites ω 1)
      ∂RunningTime.tapeLaw T) ≤ (𝔼 x, 𝔼 y, F x y) + 8 := by
  rw [← pair_mean (finTwoArrowEquiv _) F]
  exact integral_le hk hn hN ht sites (fun x => F (x 0) (x 1))
    (fun _ => lo _ _) (fun _ => hi _ _)

end OnlineMetricMatching.PathAllocation.FiniteCoins
