module

public import OnlineMetricMatching.GrowthAndCuts.SharedThreshold

/-!
# One competition per split

The net is fixed by the geometry. A single family of color prices is
shared across all guides in the same group. Among minimizers of the
shifted distance, choose a nearest center with fixed residual ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]

abbrev Nets (X : Type) := ℕ → Key → Net X
abbrev Colors := ℕ → Key → ℕ → ℝ
def raw (N : Nets X) (z : Colors) (j : ℕ) (g : Key) (x p : X) :=
  dist x p / R j - clamp (z j g ((N j g).color p))
def best (N : Nets X) (z : Colors) (j : ℕ) (g : Key) (x : X) :=
  sInf (raw N z j g x '' ((N j g).centers : Set X))
def minimizers (N : Nets X) (z : Colors) (j : ℕ) (g : Key) (x : X) :=
  (N j g).centers.filter fun p ↦ raw N z j g x p = best N z j g x
def nearest (S : Finset X) (x : X) :=
  if h : S.Nonempty then (exists_min_image S (dist x) h).choose else x

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors)

structure Valid : Prop where
  inside : ∀ j ≤ L k, ∀ g, (N j g).centers ⊆ sites k u σ j g
  cover : ∀ j ≤ L k, ∀ g, ∀ x ∈ sites k u σ j g, near x (N j g).centers (R j / 8)
  spaced : ∀ j ≤ L k, ∀ g, ∀ p ∈ (N j g).centers, ∀ t ∈ (N j g).centers,
    p ≠ t → R j / 8 ≤ dist p t
  painted : ∀ j ≤ L k, ∀ g, ∀ p ∈ (N j g).centers, (N j g).color p < (N j g).count
  colors : ∀ j ≤ L k, ∀ g, 1 ≤ (N j g).count ∧
    log ((N j g).count : ℝ) ≤ 4 * (2:ℝ)^g.1
  distinct : ∀ j ≤ L k, ∀ g, ∀ p ∈ (N j g).centers, ∀ t ∈ (N j g).centers,
    p ≠ t → dist p t ≤ 16 * R j → (N j g).color p ≠ (N j g).color t

def F (j : ℕ) (x : X) := best N z j (group k u σ j x) x
def winner (j : ℕ) (x : X) := nearest (minimizers N z j (group k u σ j x) x) x
def paint (j : ℕ) (x : X) := (N j (group k u σ j x)).color (winner k u σ N z j x)
def label (j : ℕ) (x : X) := (group k u σ j x, winner k u σ N z j x)
def together (j : ℕ) (x y : X) :=
  ∀ i ∈ levels k, j < i → label k u σ N z i x = label k u σ N z i y
def first (j : ℕ) (x y : X) :=
  j ∈ levels k ∧ together k u σ N z j x y ∧ label k u σ N z j x ≠ label k u σ N z j y
def child (j : ℕ) (x : X) := univ.filter fun y ↦
  ∀ i ∈ levels k, j ≤ i → label k u σ N z i x = label k u σ N z i y
def node (j : ℕ) (x : X) := child k u σ N z (j+1) x
def descendants (j t : ℕ) (x : X) :=
  (node k u σ N z j x).image (child k u σ N z (j+1-t))
def decay (t : ℕ) := ((2:ℝ)^t)⁻¹ * (t+1 : ℝ)^2
def W (j : ℕ) (x : X) :=
  R j * (1 + ∑ t ∈ Icc 1 (j+1), decay t * rate k (descendants k u σ N z j t x).card)

def treeWeight (H : Tree.Hierarchy X) (j : ℕ) (v : Finset X) :=
  R j * (1 + ∑ t : Fin (j+1), decay (t.val+1) * rate k (H.count j v t))

variable {S : Type} [Fintype S]

/-- One online rule controls expected cost by the weighted excess of the tree. -/
def TreeCostBound (H : Tree.Hierarchy X) (v : S → X) (C : ℝ) : Prop :=
  ∃ P : Algorithm X S, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S),
    expected v P x h ≤ C * H.nodeSum (fun j w ↦ treeWeight k H j w * H.excess v x j w)
      (H.J+1) univ

/-- Bound the sum of path weights strictly below each cut. -/
def PathWeightBound (C : ℝ) : Prop :=
  ∀ c ∈ positions k, ∀ x : X, cut k u σ c x →
    (∑ j ∈ range c, W k u σ N z j x) ≤ C * R c * m k^2

end OnlineMetricMatching.SegmentGuides
