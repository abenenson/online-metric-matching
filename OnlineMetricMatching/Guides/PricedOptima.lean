module

public import OnlineMetricMatching.Model

/-!
# Prefix prices and guide recommendations

A nested optimum specifies the occupied copies at each prefix. Its new copy determines the
recommendation. The derivative estimate uses the increment after subtracting the price of
the new request. The spatial comparison also needs the optimum for a given cost function.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open Finset Function
open scoped Classical

section
variable {X S : Type} [MetricSpace X] [Fintype S] {b : ℕ}
  (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)

def priced (θ : X → ℝ) (a : Fin b → S) := cost s x a + ∑ i, θ (s (a i))

def Guide (θ : X → ℝ) (G : Rule X S) : Prop :=
  ∀ {c : ℕ} (y : Fin c → X) (hy : c ≤ Fintype.card S), ∃ a : Fin c → S,
    Function.Injective a ∧ Set.range a = Set.range (G.run y hy) ∧
    ∀ a' : Fin c → S, Function.Injective a' → priced s y θ a ≤ priced s y θ a'

def progress (θ : X → ℝ) : {c : ℕ} →
    (y : Fin c → X) → (hy : c ≤ Fintype.card S) → Fin c → ℝ
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, y, hy, i => Fin.cases
    (sInf (priced s y θ '' {a | Function.Injective a}) -
     sInf (priced s (Fin.tail y) θ '' {a | Function.Injective a}) - θ (y 0))
    (progress θ (Fin.tail y) (Nat.le_of_succ_le hy)) i

end

variable {X S : Type} {b : ℕ} (d : X → X → ℝ) (s : S → X) (x : Fin b → X)

def guideCost (a : Fin b → S) := ∑ i, d (x i) (s (a i))

def guideOpt := sInf (guideCost d s x '' {a | Function.Injective a})

end OnlineMetricMatching.Guides
