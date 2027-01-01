module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.AffineTests
public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData

/-!
# Scalar projections for route rewards and flow margins

The fixed table supplies only geometry and weights. Its row laws never
enter a capacity calculation. Offer supply reads the common row block,
and a terminal reads its own count block unless it is the root.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FlowAtoms

open Finset Updates Planes AffineTests
open SampleTree (depth)
open SampleParameters (beta delta rho)
open SampleMenu (O)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

abbrev base := SampleLift.base G.D G.ω G.m
abbrev Edge := ↥(base G).edges

def state (μ : R → RowCharge.Law X) :=
  G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs μ) G.S

/-- Evaluate geometry at the point masses on the request sites. -/
def fixed := state G (fun r ↦ ⟨fun x ↦ if x = G.xs r then 1 else 0,
  fun _ ↦ by split <;> simp, by simp⟩)

variable (v : G.H.Vertex) (o : O R n k) (i : G.H.Vertex ⊕ X)

/-- The eligibility test and weight ignore the common laws. -/
theorem decode_fixed (μ : R → RowCharge.Law X) (u : Point G.I) :
    FlowCoordinates.decode (state G μ) (GameProduct.flow u) =
      FlowCoordinates.decode (fixed G) (GameProduct.flow u) := rfl

def mask : Finset (Option (G.H.Vertex × G.H.Vertex)) :=
  ((((fixed G).routes v).path i).filter fun j ↦
    FlowCoordinates.eligible (fixed G) v o j.1 j.2).image some

def pathMass (u : Point G.I) :=
  2 * ((fixed G).routes v).weight o * ∑ j ∈ mask G v o i, GameProduct.flow u v o j

theorem pathMass_eq (μ : R → RowCharge.Law X) (u : Point G.I) :
    pathMass G v o i u = routeFlow o (((state G μ).routes v).path i)
      (FlowCoordinates.decode (state G μ) (GameProduct.flow u) v) := by
  rw [decode_fixed, pathMass, mask, sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
    mul_sum, sum_filter]
  rfl

theorem pathMass_affine : Affine (pathMass G v o i) :=
  (Affine.mask (I := G.I) (.route v o) (mask G v o i)).smul _

def price (u : Point G.I) :=
  ((fixed G).routes v).quote (G.H.signPrice (GameProduct.sign u)) i

theorem price_eq (μ : R → RowCharge.Law X) (u : Point G.I) :
    price G v i u =
      ((state G μ).routes v).quote (G.H.signPrice (GameProduct.sign u)) i := rfl

theorem price_affine : Affine (price G v i) := by
  let L := (fixed G).routes v
  let d := fun w b ↦ (G.H.signCoeff (L.src i) w b - G.H.signCoeff (L.dst i) w b) / L.len i
  refine (Affine.sum₂ univ (fun _ : G.H.Vertex ↦ (univ : Finset Bool))
    (f := fun w b (u : Point G.I) ↦ d w b * GameProduct.sign u w b)
    (fun w _ b _ ↦ (Affine.coord (I := G.I) (.price w) b).smul _)).congr ?_
  exact fun u _ ↦ (G.H.signPrice_quote (GameProduct.sign u) L i).symm

/-- Sum the eligible entries over all endpoints for a given terminal. -/
def through (t : G.H.Vertex) (u : Point G.I) :=
  collapse (FlowCoordinates.decode (fixed G) (GameProduct.flow u) v) o t

theorem through_affine (t : G.H.Vertex) : Affine (through G v o t) :=
  Affine.sum univ (f := fun d (u : Point G.I) ↦
    FlowCoordinates.decode (fixed G) (GameProduct.flow u) v o t d)
    fun d _ ↦ Affine.ite (FlowCoordinates.eligible (fixed G) v o t d)
      ((Affine.coord (I := G.I) (.route v o) (some (t,d))).smul _) (Affine.const 0)

theorem height (e : Edge G) : G.H.ht e.val < n + 1 := G.H.mem_edges.mp e.property

def supply (e : Edge G) (u : Point G.I) :=
  let F := SampleMenu.offers G.D G.ω k (depth k) G.xs e.val (height G e)
  2 * F.weight o * ∑ x, GameProduct.common u (F.row o) x * mark (F.event o x)

theorem supply_eq (e : Edge G) {u : Point G.I} (hu : IsPoint u) :
    supply G o e u = ((state G (GameProduct.counts u hu).μ).routes e.val).cap o := by
  change _ = (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs
    (GameProduct.counts u hu).μ).cap e.val o
  rw [SampleMenu.treeOffers, SampleMenu.treeOffersBy]
  dsimp only
  rw [dite_eq_left (height G e)]
  rfl

theorem supply_affine (e : Edge G) : Affine (supply G o e) := by
  let F := SampleMenu.offers G.D G.ω k (depth k) G.xs e.val (height G e)
  exact (Affine.sum univ (f := fun x (u : Point G.I) ↦
    GameProduct.common u (F.row o) x * mark (F.event o x))
    fun x _ ↦ (Affine.coord (I := G.I) (.common (F.row o)) x).mul_const _).smul _

def demand (t : G.H.Vertex) (u : Point G.I) :=
  if t = (base G).root then (↑(∑ x, G.cap x) : ℝ) - Fintype.card R
  else ∑ j : Fin G.m, ∑ b, GameProduct.count u t b * mark (j.val < b.val.val)

theorem demand_eq (t : G.H.Vertex) {u : Point G.I} (hu : IsPoint u) :
    demand G t u = ((GameProduct.counts u hu).tree (base G)).mean t := by
  rw [demand, LiftTree.mean]
  split
  · rename_i h
    exact (ite_eq_left (show t = ((GameProduct.counts u hu).tree (base G)).root from h)).symm
  · rename_i h
    exact (ite_eq_right (show t ≠ ((GameProduct.counts u hu).tree (base G)).root from h)).symm

theorem demand_affine (t : G.H.Vertex) : Affine (demand G t) :=
  Affine.ite (t = (base G).root) (Affine.const _)
    (Affine.sum₂ (univ : Finset (Fin G.m))
      (fun _ ↦ (univ : Finset (CountIndex G.cap (G.H.cell t) (Fintype.card R))))
      (f := fun j b (u : Point G.I) ↦ GameProduct.count u t b * mark (j.val < b.val.val))
      fun _ _ b _ ↦ (Affine.coord (I := G.I) (.count t) b).mul_const _)

/-- One scalar per offer and one per terminal, including the root terminal. -/
def margin (e : Edge G) : O R n k ⊕ G.H.Vertex → Point G.I → ℝ
  | .inl r, u => (∑ t, through G e.val r t u) - supply G r e u
  | .inr t, u => (∑ r, through G e.val r t u) - demand G t u

theorem margin_affine (e : Edge G) (j : O R n k ⊕ G.H.Vertex) :
    Affine (margin G e j) := by
  cases j with
  | inl r => exact (Affine.sum univ (f := through G e.val r)
      (fun t _ ↦ through_affine G e.val r t)).sub (supply_affine G r e)
  | inr t => exact (Affine.sum univ (f := fun r ↦ through G e.val r t)
      (fun r _ ↦ through_affine G e.val r t)).sub (demand_affine G t)

end OnlineMetricMatching.PathAllocation.FlowAtoms
