module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Online metric matching

A server is a labeled copy. The map from copies to points need not be injective.
Tuples put the newest request first. A policy gives a matching of each prefix and
has to preserve its entire tail on extension. Randomness selects one policy before
the input. Finite coins suffice for the cost guarantee. After projection to the
occupied sites, only finitely many histories have at most as many requests as servers.

In v1, `MatchingBound` and `matchingBound_4_3` treat finite metrics at exponent 4/3.
`EveryMetric.matchingBound` and `EveryMetric.polynomialMatchingBound` give
the v1 results on arbitrary metrics. For v2 see `PathAllocation.Statement`,
`PathAllocation.Cost` and `PathAllocation.PolynomialTime`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

variable {X Y S : Type} {n : ℕ}

/-- Extend a chronological prefix by its newest entry. -/
abbrev push {α : Type} (y : α) (x : Fin n → α) : Fin (n + 1) → α := Fin.cons y x

/-- Occupied labels. -/
def used [DecidableEq S] (a : Fin n → S) : Finset S := univ.image a

section
variable [DecidableEq S] {a : Fin n → S}

theorem mem_used {i : S} : i ∈ used a ↔ i ∈ Set.range a := by
  simp [used, Set.mem_range]

theorem used_push (i : S) (a : Fin n → S) :
    used (push i a) = insert i (used a) := by
  ext k
  simp only [mem_insert, mem_used, push, Fin.range_cons, Set.mem_insert_iff]

theorem inj_push {i : S} :
    Injective (push i a) ↔ i ∉ used a ∧ Injective a := by
  rw [mem_used]
  exact Fin.cons_injective_iff

theorem used_card (ha : Injective a) : (used a).card = n := by
  rw [used, card_image_of_injective _ ha, card_fin]

end


/-- A deterministic irrevocable assignment on all admissible histories.
The empty server set only requires a response to the empty history. -/
structure Rule (X S : Type) [Fintype S] where
  run : ∀ {n : ℕ}, (Fin n → X) → n ≤ Fintype.card S → Fin n → S
  legal : ∀ {n : ℕ} (x : Fin n → X) h, Injective (run x h)
  past : ∀ {n : ℕ} (x : Fin n → X) (y : X) h,
    Fin.tail (run (push y x) h) = run x (Nat.le_of_succ_le h)

/-- A finite lottery with arbitrary real probabilities. -/
structure Lottery (α : Type) where
  Coin : Type
  [finite : Fintype Coin]
  prob : Coin → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  draw : Coin → α

attribute [instance] Lottery.finite

/-- Expectation under a lottery. -/
def Lottery.mean {α : Type} (p : Lottery α) (f : α → ℝ) : ℝ :=
  ∑ i, p.prob i * f (p.draw i)

/-- Randomized integral online assignment. -/
abbrev Algorithm (X S : Type) [Fintype S] := Lottery (Rule X S)

variable [MetricSpace X] {v : S → X} {x : Fin n → X} {a : Fin n → S}

/-- Ordinary matching cost. -/
def cost (v : S → X) (x : Fin n → X) (a : Fin n → S) : ℝ :=
  ∑ r, dist (x r) (v (a r))

theorem cost_push (y : X) (i : S) :
    cost v (push y x) (push i a) = dist y (v i) + cost v x a := by
  simp [cost, Fin.sum_univ_succ, push]

theorem cost_nonneg : 0 ≤ cost v x a :=
  sum_nonneg fun _ _ ↦ dist_nonneg

/-- Offline optimum. Only queried for feasible lengths. -/
def opt (v : S → X) (x : Fin n → X) : ℝ :=
  sInf (cost v x '' {a : Fin n → S | Injective a})

variable [Fintype S]

theorem feasible (hn : n ≤ Fintype.card S) : ∃ a : Fin n → S, Injective a := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (α := Fin n) (β := S) (by rwa [Fintype.card_fin])
  exact ⟨e, e.injective⟩

/-- The infimum is attained, also for a short prefix. -/
theorem exists_optimal (v : S → X) (x : Fin n → X) (hn : n ≤ Fintype.card S) :
    ∃ a : Fin n → S, Injective a ∧ cost v x a = opt v x ∧
      ∀ b : Fin n → S, Injective b → cost v x a ≤ cost v x b := by
  obtain ⟨a, ha, hl⟩ := Set.exists_min_image {a : Fin n → S | Injective a}
    (cost v x) (Set.toFinite _) (feasible hn)
  refine ⟨a, ha, Eq.symm (IsLeast.csInf_eq ⟨⟨a, ha, rfl⟩, ?_⟩), hl⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hl b hb

theorem opt_le (ha : Injective a) : opt v x ≤ cost v x a := by
  obtain ⟨_, _, he, hl⟩ := exists_optimal v x
    (by simpa using Fintype.card_le_of_injective a ha)
  exact he.ge.trans (hl _ ha)

theorem opt_nonneg (hn : n ≤ Fintype.card S) : 0 ≤ opt v x := by
  obtain ⟨_, _, he, _⟩ := exists_optimal v x hn
  exact he ▸ cost_nonneg (v := v) (x := x) (a := _)

/-- Expected total cost on one fixed history. -/
def expected (v : S → X) (p : Algorithm X S) (x : Fin n → X)
    (h : n ≤ Fintype.card S) : ℝ :=
  p.mean fun r ↦ cost v x (r.run x h)

/-- The same algorithm must work on every feasible sequence. -/
def Competitive (v : S → X) (p : Algorithm X S) (R : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S), expected v p x h ≤ R * opt v x

/-- Competitive guarantee for finite metrics. The parameter is the full exponent of
`10 + log k`. A single positive absolute constant controls both losses. -/
def MatchingBound (exponent : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] [Finite X]
    (k : ℕ), 1 ≤ k → ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
      Competitive v p (C * (10 + Real.log k) ^ exponent *
        (1 + Real.log (10 + Real.log k)) ^ C)

end OnlineMetricMatching
