module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsHeight

/-!
# Arithmetic of a gradient and a pure reply

The level rules below keep the signs and price comparisons exact. Only
logarithms use the finite series. Neither an exponential nor a logarithm of
a zero argument is required for an active route. The statements concern
evaluation of the indicated expressions, independently of a regret bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.UpdateBits
open Finset LogSeries GridArithmetic RunningTime.RAM

variable {L d n : ℕ} {x y z γ ω : ℝ} {P : ℝ → Prop} {I : Type}

lemma Level.up (h : Level L P d x) : Level L P (d+1) x := StepVal.keep h

lemma Level.add (h : Level L P d x) (g : Level L P d y) :
    Level L P (d+1) (x+y) := StepVal.add h g

lemma Level.sub (h : Level L P d x) (g : Level L P d y) :
    Level L P (d+1) (x-y) := StepVal.sub h g

lemma Level.mul (h : Level L P d x) (g : Level L P d y) :
    Level L P (d+1) (x*y) := StepVal.mul h g

lemma Level.div (h : Level L P d x) (g : Level L P d y) (hp : 0 < y) :
    Level L P (d+1) (x/y) := StepVal.div h g hp

lemma two_level (L d : ℕ) (P : ℝ → Prop) : Level L P (d+2) 2 := by
  rw [show (2 : ℝ) = 1+1 by norm_num]
  exact StepVal.add StepVal.one StepVal.one

/-- Count tails are restricted sums. Flow prefixes apply the offer multiplier
to a restricted sum of route coordinates. -/
theorem tail_flow (s : Finset I) (f : I → ℝ) (hs : s.card ≤ L)
    (hf : ∀ i ∈ s, Level L P d (f i)) (ho : Level L P d ω) :
    Level L P (d+1) (∑ i ∈ s, f i) ∧
    Level L P (d+4) (2 * ω * ∑ i ∈ s, f i) := by
  have ht : Level L P (d+1) (∑ i ∈ s, f i) := StepVal.sum s f hs hf
  exact ⟨ht, ((two_level L d P).mul ho.up.up).mul ht.up.up⟩

/-- Includes arbitrary partial dot products of the mixed coordinates. -/
theorem affine_level (s : Finset I) (a f : I → ℝ) (hs : s.card ≤ L)
    (hx : Level L P d x) (ha : ∀ i ∈ s, Level L P d (a i))
    (hf : ∀ i ∈ s, Level L P d (f i)) :
    Level L P (d+3) (x + ∑ i ∈ s, a i * f i) :=
  hx.up.up.add (StepVal.sum s _ hs fun i hi ↦ (ha i hi).mul (hf i hi))

/-- Products and sums of these terms give the ordinary polynomial product rule. -/
def productSlope [DecidableEq I] (s : Finset I) (v dv : I → ℝ) :=
  ∑ i ∈ s, dv i * ∏ j ∈ s.erase i, v j

theorem product_level [DecidableEq I] (s : Finset I) (v dv : I → ℝ) (hs : s.card ≤ L)
    (hv : ∀ i ∈ s, Level L P d (v i)) (hd : ∀ i ∈ s, Level L P d (dv i)) :
    Level L P (d+3) (productSlope s v dv) := by
  apply StepVal.sum s _ hs
  intro i hi
  exact (hd i hi).up.mul (StepVal.prod _ v (card_erase_le.trans hs)
    fun j hj ↦ hv j (mem_of_mem_erase hj))

/-- The two penalties allow the zero supergradient at a tie. -/
def penaltySlope (absolute : Bool) (x dx : ℝ) :=
  if 0 < x then -dx else if absolute ∧ x < 0 then dx else 0

theorem penalty_level (absolute : Bool) (hx : Level L P d x) (hy : Level L P d y) :
    Level L P (d+1) |x| ∧ Level L P (d+1) (max x 0) ∧
    Level L P (d+1) (penaltySlope absolute x y) := by
  have hz : Level L P (d+1) 0 := by simpa using
    (show Level L P (d+1) ((0 : ℕ) : ℝ) from StepVal.nat (Nat.zero_le L))
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total 0 x with he | he
    · rw [abs_of_nonneg he]; exact hx.up
    · rw [abs_of_nonpos he]; exact StepVal.neg hx
  · rcases le_total 0 x with he | he
    · rw [max_eq_left he]; exact hx.up
    · rw [max_eq_right he]; exact hz
  · unfold penaltySlope
    split
    · exact StepVal.neg hy
    split
    · exact hy.up
    · exact hz

/-- The rational program adds two exactly, then subtracts one for the derivative. -/
def routeSlope (ω y : ℝ) (n : ℕ) := (upper (2 * ω / y) n + 2) - 1

/-- This identity concerns the analytic target only. -/
theorem route_log (ho : 0 < ω) (hy : 0 < y) :
    Real.log (2 * Real.exp 2 * ω / y) = Real.log (2 * ω / y) + 2 := by
  rw [show 2 * Real.exp 2 * ω / y = 2 * ω / y * Real.exp 2 by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_exp]

theorem route_error {B : ℝ} (hb : 0 < B) (ho : 0 < ω) (hy : 0 < y)
    (hl : 1 / B ≤ 2 * ω / y) (hu : 2 * ω / y ≤ B) (n : ℕ) :
    let diff := routeSlope ω y n - (Real.log (2 * Real.exp 2 * ω / y) - 1)
    0 ≤ diff ∧ diff ≤ B / ((n : ℝ) + 1) := by
  obtain ⟨ha, hc, _, _, hw⟩ := bounds hb hl hu n
  simp only [routeSlope, route_log ho hy]
  constructor <;> linarith

/-- A coordinate contribution before multiplication by its outside coefficient.
Affine arguments and their directions are evaluated at the same depth. A
constant zero logarithm term uses the linear case with zero derivative. -/
inductive Contribution (L : ℕ) (P : ℝ → Prop) (d : ℕ) : ℝ → Prop
  | linear {x : ℝ} : Level L P d x → Contribution L P d x
  | penalty (absolute : Bool) {x dx : ℝ} : Level L P d x → Level L P d dx →
      Contribution L P d (penaltySlope absolute x dx)
  | poly {I : Type} [DecidableEq I] (s : Finset I) (v dv : I → ℝ) :
      s.card ≤ L → (∀ i ∈ s, Level L P d (v i)) → (∀ i ∈ s, Level L P d (dv i)) →
      Contribution L P d (productSlope s v dv)
  | entropy {x dx : ℝ} {n : ℕ} : Level L P d x → Level L P d dx → 0 < x → n ≤ L →
      Contribution L P d ((1 + upper x n) * dx)
  | route {ω y dy : ℝ} {n : ℕ} : Level L P d ω → Level L P d y → Level L P d dy →
      0 < ω → 0 < y → n ≤ L → Contribution L P d (routeSlope ω y n * dy)

theorem contribution_level (h : Contribution L P d x) : Level L P (d+8) x := by
  have h1 : Level L P (d+1) 1 := StepVal.one
  cases h with
  | linear hx => exact liftLevel hx (by omega)
  | penalty a hx hy => exact liftLevel (penalty_level a hx hy).2.2 (by omega)
  | poly s v dv hs hv hd => exact liftLevel (product_level s v dv hs hv hd) (by omega)
  | @entropy x dx n hx hd hp hn =>
    have he : Level L P (d+1) (upper x n) := StepVal.log hx hp hn .hi
    exact liftLevel ((h1.add he).mul hd.up.up) (by omega)
  | @route ω y dy n ho hy hd hp hq hn =>
    have ha := ((two_level L d P).mul ho.up.up).div hy.up.up.up hq
    have he : Level L P (d+5) (upper (2 * ω / y) n) :=
      StepVal.log ha (by positivity) hn .hi
    have ht := (he.add (two_level L (d+3) P)).sub (liftLevel h1 (by omega))
    exact ht.mul (liftLevel hd (by omega))

/-- Any prefix of the weighted sum, including the chain factor for mixing. -/
theorem gradient_level (s : Finset I) (c v : I → ℝ) (hs : s.card ≤ L)
    (hg : Level L P d γ) (hc : ∀ i ∈ s, Level L P d (c i))
    (hv : ∀ i ∈ s, Contribution L P d (v i)) :
    Level L P (d+11) ((1 - γ) * ∑ i ∈ s, c i * v i) := by
  have ha : Level L P (d+10) (∑ i ∈ s, c i * v i) :=
    StepVal.sum s _ hs fun i hi ↦
      (liftLevel (hc i hi) (show d ≤ d+8 by omega)).mul (contribution_level (hv i hi))
  exact Level.mul (StepVal.sub StepVal.one (liftLevel hg (by omega))) ha

/-- Exact operands for all comparisons, and an attaining pure response. -/
theorem pure_reply (s : Finset I) (f dist : I → ℝ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Level L P d (f i)) (hd : ∀ i ∈ s, Level L P d (dist i)) :
    (∀ i ∈ s, Level L P (d+4) (f i + dist i / 2)) ∧
    ∃ i ∈ s, ∀ j ∈ s, f i + dist i / 2 ≤ f j + dist j / 2 := by
  refine ⟨fun i hi ↦ ?_, s.exists_min_image (fun j ↦ f j + dist j / 2) hs⟩
  exact (hf i hi).up.up.up.add ((hd i hi).up.up.div (two_level L d P) (by norm_num))

end OnlineMetricMatching.PathAllocation.UpdateBits
