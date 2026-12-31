module

public import OnlineMetricMatching.RunningTime.Policy.IndexedGuides
public import OnlineMetricMatching.RunningTime.Geometry.Palette
public import OnlineMetricMatching.RunningTime.GuideCommands.OrderedCenters
public import OnlineMetricMatching.RunningTime.UniformCoins.RankedCost
public import OnlineMetricMatching.RunningTime.UniformCoins.RectangularLayout

/-!
# The normalized instance and its tape coordinates

The point order is fixed by the local copy numbers. The family of
greedy nets is defined on the whole real line by clamping the threshold.
At the selected threshold it is exactly the net computed by the geometry
pass. All guide and private draws use the same rectangular layout.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

open Competition Offers TreeCommands
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}

structure Job (k T : ℕ) (X S : Type) [MetricSpace X] [Fintype X] [Fintype S] where
  v : S → X
  onto : Surjective v
  order : S ≃ Fin (Fintype.card S)
  space : Space k X
  size : Fintype.card S ≤ k
  pos : 0 < Fintype.card S
  room : (k+1)^29 ≤ T

namespace Job

variable (A : Job k T X S)

def input (u : ℝ) (σ : Offset k) : Geometry.Input k X S :=
  ⟨A.v,A.onto,A.order,A.space,A.size,clamp u,clamp_bounds u,σ⟩

def family : Family k X := fun u σ ↦ Geometry.nets (A.input u σ)

lemma valid (u : ℝ) (σ : Offset k) : Valid k u σ (A.family u σ) := by
  have e : clamp (clamp u) = clamp u := Tree.Plan.clamp_eq (clamp_bounds u)
  have h : Valid k (clamp u) σ (A.family u σ) := Geometry.nets_valid (A.input u σ)
  have hs (j : ℕ) (g : Key) : SegmentGuides.sites (X := X) k (clamp u) σ j g =
      SegmentGuides.sites k u σ j g := by
    have hi (x : X) : group k (clamp u) σ j x = group k u σ j x := by
      have hi (i : ℕ) : SegmentGuides.index k (clamp u) i x = SegmentGuides.index k u i x := by
        have hp : passing k (clamp u) i x = passing k u i x :=
          filter_congr fun _ _ ↦ by simp only [pass,e]
        rw [SegmentGuides.index,SegmentGuides.index,hp]
      have hf : SegmentGuides.free k (clamp u) x = SegmentGuides.free k u x :=
        filter_congr fun _ _ ↦ by simp only [protects,top,SegmentGuides.a,hi]
      have hc : cut k (clamp u) σ j x ↔ cut k u σ j x := by
        simp only [cut,SegmentGuides.count,hf]
      simp only [group,hc,hi]
    exact filter_congr fun x _ ↦ by rw [hi]
  refine ⟨?_,?_,h.spaced,h.painted,h.colors,h.distinct⟩
  · intro j hj g
    rw [← hs]
    exact h.inside _ hj _
  · intro j hj g x hx
    exact h.cover j hj g x (by rwa [hs])

lemma palette (u : ℝ) (σ : Offset k) (l : Groups k) :
    Competition.count (A.family u σ) l ≤ k := Geometry.palette_le (A.input u σ) _ _

def layout : RunningTime.Layout A.family T :=
  RunningTime.Layout.rectangular A.space.positive A.room A.palette
    (siteIndex A.onto A.order A.size) (pickSite A.onto A.order)

def guidesAt (u : ℝ) (σ : Offset k) : FamilyOfRules k (A.family u σ) S :=
  recommendations A.v A.order A.space (A.valid u σ)

variable (ω : Tape T)

def info := A.input (ω A.layout.threshold) (offset k (clamp (ω A.layout.residue)))
def net := A.family (A.info ω).u (A.info ω).σ

lemma net_eq : A.net ω = Geometry.nets (A.info ω) := by
  have hi (u : ℝ) (σ : Offset k) : A.input (clamp u) σ = A.input u σ := by
    unfold input
    simp only [Tree.Plan.clamp_eq (show clamp u ∈ Set.Icc (0:ℝ) 1 from clamp_bounds u)]
  exact congrArg Geometry.nets (hi _ _)

lemma net_valid : Valid k (A.info ω).u (A.info ω).σ (A.net ω) := A.valid _ _

def draws : Sample k (A.net ω) :=
  drawBlock (A.layout.guides (A.info ω).u (A.info ω).σ) rates ω

def center := Winners.center (A.info ω) (A.net ω) (colors (A.draws ω))

lemma chosen : Chosen k (A.info ω).u (A.info ω).σ (A.net ω) (colors (A.draws ω)) (A.center ω) :=
  Winners.chosen _ _ _ (A.net_valid ω)

def tag := winnerID k (A.info ω).u (A.info ω).σ (A.center ω) A.onto A.order
def rules := (outcome (A.guidesAt (A.info ω).u (A.info ω).σ) (A.draws ω)).2
def cells := hierarchy A.space (A.net_valid ω) (A.chosen ω)
def slots : PrivateTree.Slots (A.cells ω) T := ⟨A.layout.nodes,A.layout.pick⟩
def service := PrivateTree.ranked (A.slots ω) A.v A.order ω

end Job

end OnlineMetricMatching.RunningTime.RAM
