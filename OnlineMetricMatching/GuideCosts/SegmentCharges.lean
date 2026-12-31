module

public import OnlineMetricMatching.SplitCompetition.ColorCoins
public import OnlineMetricMatching.Guides.PricedOptima

/-!
# Spatial prices and the signed stop charge

The joint lottery uses the same center coins for every guide on every
history. The stop estimate is signed. Endpoint charges use the first split
event at or above a position, excluding pairs that never separate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]

structure Coins where
  color : Colors
  tilt : ℕ → ℝ
  stop : ℝ

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (r : ℕ)

def window (j : ℕ) := (positions k).filter fun c ↦ c ≤ j ∧ j ≤ c + q k
def w (j : ℕ) (x : X) :=
  (m k)⁻¹ + m k * ind (ordinal k u σ j x = r) +
    m k^2 * ∑ c ∈ window k j, R c / R j * I k u σ r c x
def p (j : ℕ) (x : X) := a k u j x * w k u σ r j x
def Z (x : X) := if 0 < D k u σ r x then m k^2 * R (D k u σ r x) else 0
def Phi (v : ℝ) := ∑' t : ℕ, max 0 (v - 2^t / m k)
def price (o : Coins) (x : X) :=
  (∑ j ∈ levels k, R j * (p k u σ r j x * F k u σ N o.color j x +
    Phi k (p k u σ r j x) * clamp (o.tilt j))) + Z k u σ r x * clamp o.stop
def guideDist (x y : X) :=
  dist x y + sSup (Set.range fun o ↦ |price k u σ N r o x - price k u σ N r o y|)

/-- Formulas for a guide's price and its auxiliary distance. -/
def GuidePriceFormulas : Prop :=
  (∀ o : Coins, ∀ x : X, price k u σ N r o x =
    (∑ j ∈ levels k, R j * (p k u σ r j x * F k u σ N o.color j x +
      Phi k (p k u σ r j x) * clamp (o.tilt j))) + Z k u σ r x * clamp o.stop) ∧
  ∀ x y : X, guideDist k u σ N r x y =
    dist x y + sSup (Set.range fun o ↦ |price k u σ N r o x - price k u σ N r o y|)

abbrev Family (k : ℕ) (X : Type) := ℝ → Offset k → Nets X

/-- Bound the sum of expected guide distances for a fixed pair of sites. -/
def GuideDistanceBound (P : Lottery ℝ) (B : Family k X) (C : ℝ) : Prop :=
  ∀ x y : X, (∑ t ∈ guides k, P.mean (fun v ↦ offsetMean k (fun s ↦
    guideDist k v s (B v s) t x y))) ≤ C * m k * K k * dist x y

/-- Bound the total split weight of all guides, averaged over the common offset. -/
def MeanWeightBound (C : ℝ) : Prop :=
  ∀ j ∈ levels k, ∀ x : X, offsetMean k (fun s ↦ ∑ t ∈ guides k, w k u s t j x) ≤ C * m k

def influence (x y : X) : ℝ :=
  ((levels k).sup fun j ↦ if a k u j x ≠ a k u j y then
    max (if m k^2 ≤ a k u j x then (2:ℕ)^top k u j x else 0)
      (if m k^2 ≤ a k u j y then (2:ℕ)^top k u j y else 0) else 0 : ℕ)

/-- A cut or segment disagreement controls the scale and local growth via the changed
protecting intervals. Zero influence represents an absent maximum. -/
def DisagreementBound : Prop :=
  ∀ j ∈ levels k, ∀ x y : X,
    (¬ (cut k u σ j x ↔ cut k u σ j y)) ∨ ordinal k u σ j x ≠ ordinal k u σ j y →
      R j ≤ influence k u x y ∧ R j * max (a k u j x) (a k u j y) ≤ 2 * T k u x y

variable {S : Type} [Fintype S]
abbrev World (X S : Type) [Fintype S] := Colors × (ℕ → Rule X S)
variable (v : S → X) (P : Lottery (World X S))
def target {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n)
    (o : World X S) := v ((o.2 r).run x h i)

/-- One joint lottery controls separation and signed stop costs on every history. -/
def GuideBudgetBound (C : ℝ) : Prop :=
  ∀ t ∈ guides k, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    ∃ b : Fin n → ℝ, (∑ i, b i) ≤ 4 * Guides.guideOpt (guideDist k u σ N t) v x ∧
    ∀ i, 0 ≤ b i ∧ (∀ j ∈ levels k, R j * P.mean (fun o ↦
      ind (first k u σ N o.1 j (x i) (target t v x h i o))) ≤ C * b i / w k u σ t j (x i)) ∧
      P.mean (fun o ↦ Z k u σ t (target t v x h i o) - Z k u σ t (x i)) ≤ C * b i

def separatedAbove (z : Colors) (c : ℕ) (x y : X) :=
  ∃ j ∈ levels k, c ≤ j ∧ first k u σ N z j x y

/-- An incident cut charges separation above it to the guide's step budget. -/
def EndpointChargeBound {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n) (b C : ℝ) : Prop :=
  ∀ c ∈ positions k, endpoint k u σ r c (x i) →
    P.mean (fun o ↦ m k^2 * R c * ind (separatedAbove k u σ N o.1 c (x i)
      (target r v x h i o))) ≤ C * b

def eligible (z : Colors) (y : ℕ → X) (x : X) (j : ℕ) :=
  first k u σ N z j x (y (ordinal k u σ j x))
def move (z : Colors) (y : ℕ → X) (x : X) :=
  let A := (levels k).filter (eligible k u σ N z y x)
  if h : A.Nonempty then y (ordinal k u σ (A.max' h) x) else x

end OnlineMetricMatching.SegmentGuides
