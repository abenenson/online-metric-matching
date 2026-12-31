module

public import OnlineMetricMatching.GrowthAndCuts.NormalizedSpace
public import OnlineMetricMatching.TreeRule.RecursiveCost
public import OnlineMetricMatching.Prices.WeightedDerivatives

/-!
# Growth classes and cuts from a shared threshold

One scalar controls all the high-growth tests. A group key contains the
dyadic exponent and the actual cut bit. The shifted quotient of the rank
counts the cuts above a split, so the same residue applies on every path.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]

variable (k : ℕ)
def bits (n : ℕ) := ⌈log (n : ℝ) / log 2⌉₊
def K : ℝ := 10 + bits k
def R (j : ℕ) : ℝ := 2 ^ j
def ell := ⌈log (K k) / log 2 / 3⌉₊
def period := 2 ^ ell k
def m : ℝ := period k
def q := 3 * ell k
def positions := Icc 1 (L k)
def guides := Icc 1 (1 + ⌈L k / m k⌉₊)
abbrev Offset := Fin (period k)
def offsetMean : Mean (Offset k) := fun f ↦ (∑ σ, f σ) / m k

def M (i : ℤ) (x : X) : ℝ := i + (bits (ball i x).card : ℝ)
def G (t j : ℕ) (x : X) := M ((j : ℤ) + t) x - M ((j : ℤ) - t) x
def classes := range (bits (12 + bits k) + 1)
def high (j b : ℕ) : Finset X := univ.filter fun y ↦ 2^b ≤ G 6 j y

variable (u : ℝ)

def pass (j b : ℕ) (x : X) := near x (high j b) (R j * clamp u / 256)
def passing (j : ℕ) (x : X) := (classes k).filter fun b ↦ pass u j b x
def index (j : ℕ) (x : X) := (passing k u j x).sup id
def a (j : ℕ) (x : X) : ℝ := 2 ^ index k u j x
def T (x y : X) := ∑ j ∈ levels k, R j * |a k u j x - a k u j y|
def top (i : ℕ) (x : X) := i + (index k u i x - 2 * ell k)
def protects (c : ℕ) (x : X) :=
  ∃ i ∈ levels k, m k ^ 2 ≤ a k u i x ∧ i ≤ c + q k ∧ c ≤ top k u i x
def free (x : X) := (positions k).filter fun c ↦ ¬ protects k u c x
def count (j : ℕ) (x : X) := ((free k u x).filter (j < ·)).card

variable (σ : Offset k)
def cut (c : ℕ) (x : X) :=
  c ∈ free k u x ∧ count k u (c-1) x % period k = σ.val
def shift := (period k - σ.val) % period k
def ordinal (j : ℕ) (x : X) := 1 + (count k u j x + shift k σ) / period k
def segment (r : ℕ) (x : X) := (levels k).filter fun j ↦ ordinal k u σ j x = r
def present (r : ℕ) (x : X) := (segment k u σ r x).Nonempty
def U (r : ℕ) (x : X) :=
  if h : present k u σ r x then (segment k u σ r x).max' h else 0
def D (r : ℕ) (x : X) :=
  if h : present k u σ r x then (segment k u σ r x).min' h else 0
def endpoint (r c : ℕ) (x : X) :=
  cut k u σ c x ∧ (ordinal k u σ c x = r ∨ ordinal k u σ (c-1) x = r)
def I (r c : ℕ) (x : X) := ind (endpoint k u σ r c x)
abbrev Key := ℕ × Bool
def group (j : ℕ) (x : X) : Key := (index k u j x, decide (cut k u σ j x))
def sites (j : ℕ) (g : Key) : Finset X := univ.filter fun x ↦ group k u σ j x = g

def rate (n : ℕ) := 100 * log (K k) + 2 * log n
def faceMean {Ω ι : Type} [Fintype ι] (E : Mean Ω) (face : ι → Ω → Ω)
    (n : ι → ℕ) (J : Ω → ℝ) :=
  E J + ∑ i, Tree.density (rate k (n i)) 1 * E (fun ω ↦ J (face i ω))

/-- Bound the mean selected derivative by the family rate times the face budget. -/
def WinningDerivativeBound {Ω ι : Type} [Fintype ι] (E : Mean Ω) (face : ι → Ω → Ω)
    (n : ι → ℕ) (N : ℕ) (J : Ω → ℝ) (partialJ : ι → Ω → ℝ) (select : Ω → ι) : Prop :=
  E (fun ω ↦ partialJ (select ω) ω) ≤ rate k N * faceMean k E face n J

/-- Expected variation of dyadic growth classes along each fixed edge. -/
def GrowthVariationBound (P : Lottery ℝ) (C : ℝ) : Prop :=
  ∀ x y : X, P.mean (fun v ↦ T k v x y) ≤ C * K k * dist x y

end OnlineMetricMatching.SegmentGuides
