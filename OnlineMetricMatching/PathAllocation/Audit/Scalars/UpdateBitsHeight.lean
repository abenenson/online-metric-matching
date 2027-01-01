module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LogSeriesBits
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Height calculus for a single gradient evaluation

A level permits a finite reduction of bounded fanout, including any partial
reduction, or one arithmetic operation. The logarithm level includes the
live rational registers of its power recurrence. Depth counts nested
reductions, not individual additions. `level_fits` bounds every level up
to a fixed depth, and `height_poly` proves polynomial closure.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.UpdateBits
open Finset LogSeries GridArithmetic RunningTime.RAM

variable {L b n j d : ℕ} {x y : ℝ} {P : ℝ → Prop} {I : Type}

lemma natFits (h : j ≤ L) : Fits L (j : ℝ) :=
  (Fits.of_nat h).mono (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := L)).le)

/-- Any partial sum, in any enumeration. -/
theorem sumFits (s : Finset I) (f : I → ℝ) (h : ∀ i ∈ s, Fits b (f i)) :
    Fits (s.card * (b + 1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.zero
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm (f i), card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    exact (ih fun k hk ↦ h k (mem_insert_of_mem hk)).add (h i (mem_insert_self _ _))

/-- Any partial product, including the empty product. -/
theorem prodFits (s : Finset I) (f : I → ℝ) (h : ∀ i ∈ s, Fits b (f i)) :
    Fits (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.one
  | @insert i s hi ih =>
    rw [prod_insert hi, mul_comm (f i), card_insert_of_notMem hi, Nat.succ_mul]
    exact (ih fun k hk ↦ h k (mem_insert_of_mem hk)).mul (h i (mem_insert_self _ _))

/-- Values computed by the finite log loop on a positive argument. -/
inductive LogRegister (x : ℝ) (n : ℕ) : ℝ → Prop
  | arg : LogRegister x n (argument x)
  | base : LogRegister x n (1 - argument x)
  | counter {j : ℕ} (hj : j ≤ n + 1) : LogRegister x n j
  | power {j : ℕ} (hj : j ≤ n) : LogRegister x n ((1 - argument x) ^ j)
  | term {j : ℕ} (hj : j < n) :
      LogRegister x n ((1 - argument x) ^ (j + 1) / ((j : ℝ) + 1))
  | acc {j : ℕ} (hj : j ≤ n) : LogRegister x n (partialSum (argument x) j)
  | denom : LogRegister x n (((n : ℝ) + 1) * argument x)
  | error : LogRegister x n (width x n)
  | widened : LogRegister x n (partialSum (argument x) n + width x n)
  | lo : LogRegister x n (lower x n)
  | hi : LogRegister x n (upper x n)

/-- A single level of a bounded arithmetic expression. A reduction can
use any subset of indices, so all partial accumulators are included. -/
inductive StepVal (L : ℕ) (P : ℝ → Prop) : ℝ → Prop
  | keep {x : ℝ} : P x → StepVal L P x
  | nat {j : ℕ} : j ≤ L → StepVal L P j
  | one : StepVal L P 1
  | neg {x : ℝ} : P x → StepVal L P (-x)
  | add {x y : ℝ} : P x → P y → StepVal L P (x + y)
  | sub {x y : ℝ} : P x → P y → StepVal L P (x - y)
  | mul {x y : ℝ} : P x → P y → StepVal L P (x * y)
  | div {x y : ℝ} : P x → P y → 0 < y → StepVal L P (x / y)
  | power {x : ℝ} {j : ℕ} : P x → j ≤ L → StepVal L P (x ^ j)
  | sum {I : Type} (s : Finset I) (f : I → ℝ) : s.card ≤ L → (∀ i ∈ s, P (f i)) →
      StepVal L P (∑ i ∈ s, f i)
  | prod {I : Type} (s : Finset I) (f : I → ℝ) : s.card ≤ L → (∀ i ∈ s, P (f i)) →
      StepVal L P (∏ i ∈ s, f i)
  | log {x y : ℝ} {n : ℕ} : P x → 0 < x → n ≤ L → LogRegister x n y → StepVal L P y

/-- Explicit majorant for one level, allowing a full series of length L. -/
def nextBits (L b : ℕ) :=
  b + b + 1 + (L + 1) + (L + 1 + b) + (L * (b + 1) + (L + 1)) +
    L * (L * (b + 1) + (L + 1) + 1) + 1

theorem logFits (h : Fits b x) (hp : 0 < x) (hn : n ≤ L) (hr : LogRegister x n y) :
    Fits (nextBits L b) y := by
  have hc : Nat.clog 2 (n + 1) ≤ L + 1 :=
    Nat.clog_le_of_le_pow ((Nat.succ_le_succ hn).trans (Nat.lt_two_pow_self).le)
  have ha := argument_fits h hp
  have hm := Nat.mul_le_mul_right (b + 1) hn
  have hs := Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add hm hc) (le_refl 1))
  have hw := width_fits h hp n
  have he := endpoints_fits h hp n
  unfold nextBits
  cases hr with
  | arg => exact ha.mono (by omega)
  | base =>
    rw [sub_eq_add_neg]
    exact (Fits.one.add ha.neg).mono (by omega)
  | counter hj => exact (Fits.of_nat hj).mono (by omega)
  | power hj =>
    have := Nat.mul_le_mul_right (b + 1) hj
    exact (power_fits ha _).mono (by omega)
  | term hj => exact (term_fits ha hj).mono (by omega)
  | acc hj =>
    exact (partialSum_fits ha hj).mono ((Nat.mul_le_mul_right _ hj).trans (by omega))
  | denom =>
    rw [← Nat.cast_add_one]
    exact ((Fits.of_nat (le_refl _)).mul ha).mono (by omega)
  | error => exact hw.mono (by omega)
  | widened => exact ((partialSum_fits ha (le_refl n)).add hw).mono (by omega)
  | lo => exact he.1.mono (by omega)
  | hi => exact he.2.mono (by omega)

theorem step_fits (h : ∀ z, P z → Fits b z) (hx : StepVal L P x) :
    Fits (nextBits L b) x := by
  have hu : L * b ≤ L * (b + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold nextBits
  cases hx with
  | keep ha => exact (h _ ha).mono (by omega)
  | nat hj => exact (natFits hj).mono (by omega)
  | one => exact Fits.one.mono (by omega)
  | neg ha => exact (h _ ha).neg.mono (by omega)
  | add ha hb => exact ((h _ ha).add (h _ hb)).mono (by omega)
  | sub ha hb =>
    rw [sub_eq_add_neg]
    exact ((h _ ha).add (h _ hb).neg).mono (by omega)
  | mul ha hb => exact ((h _ ha).mul (h _ hb)).mono (by omega)
  | div ha hb hp => exact ((h _ ha).div (h _ hb) hp).mono (by omega)
  | power ha hj => exact ((h _ ha).pow _).mono ((Nat.mul_le_mul_right _ hj).trans (by omega))
  | sum s f hs hf =>
    exact (sumFits s f fun i hi ↦ h _ (hf i hi)).mono
      ((Nat.mul_le_mul_right _ hs).trans (by omega))
  | prod s f hs hf =>
    exact (prodFits s f fun i hi ↦ h _ (hf i hi)).mono
      ((Nat.mul_le_mul_right _ hs).trans (by omega))
  | log ha hp hn hr => exact logFits (h _ ha) hp hn hr

/-- Values generated from the input predicate P in at most d levels. -/
def Level (L : ℕ) (P : ℝ → Prop) : ℕ → ℝ → Prop
  | 0 => P
  | d + 1 => StepVal L (Level L P d)

/-- Iterated polynomial for fixed nesting depth. -/
def height (L b : ℕ) : ℕ → ℕ
  | 0 => b
  | d + 1 => nextBits L (height L b d)

lemma liftLevel {e : ℕ} (h : Level L P d x) (he : d ≤ e) : Level L P e x := by
  induction he with
  | refl => exact h
  | step _ ih => exact StepVal.keep ih

theorem level_fits (h : ∀ z, P z → Fits b z) (hx : Level L P d x) :
    Fits (height L b d) x := by
  induction d generalizing x with
  | zero => exact h x hx
  | succ d ih => exact step_fits (P := Level L P d) (fun z hz ↦ ih hz) hx

/-- The depth is fixed across input sizes. The fanout and the term count can grow. -/
theorem height_poly {l f : ℕ → ℕ} (hl : Poly l) (hf : Poly f) (d : ℕ) :
    Poly (fun k ↦ height (l k) (f k) d) := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    simp only [height, nextBits]
    repeat' first | exact ih | exact hl | apply Poly.add | apply Poly.mul | apply Poly.const

end OnlineMetricMatching.PathAllocation.UpdateBits
