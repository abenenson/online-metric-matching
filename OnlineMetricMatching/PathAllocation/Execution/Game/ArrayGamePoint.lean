module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayEntriesKeys
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePointEnv
import OnlineMetricMatching.PathAllocation.Solver.GameProductSize

/-!
# Coordinates of the sampled product point

`Env.coord_spec` reads any typed coordinate. The five projection lemmas specialize
it to the natural keys available to the objective readers. A route uses two
vertices and skips the dummy. A branch reads the joint mass directly.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env

open LocalArrays
open ArraySites (Reads siteCount)

variable {Γ : Scope} (E : Env Γ)

/-- Use the same fiber layout at the requested key and under the normalization sum. -/
def coord (row col : Expr Γ ℕ) : Expr Γ ℝ :=
  ArrayPoint.read E.mode (ArrayLayout.baseE 0) E.stride row col
    (E.fiber row) (E.outer.fiber row.outer)

/-- The sign column is zero for false and one for true. -/
def sign (v bit : Expr Γ ℕ) : Expr Γ ℝ := E.coord (ArrayEntries.price v) bit

/-- Shared marginal of a unit row at a site. -/
def common (r x : Expr Γ ℕ) : Expr Γ ℝ :=
  E.coord (ArrayEntries.common (ArraySupport.verts E.run) r) x

/-- The logical count is also its physical column number. -/
def count (v i : Expr Γ ℕ) : Expr Γ ℝ :=
  E.coord (ArrayEntries.count (ArraySupport.verts E.run) E.rows v) i

/-- Joint mass of a remaining count and a destination. -/
def branch (v r i x : Expr Γ ℕ) : Expr Γ ℝ :=
  E.coord (ArrayEntries.branch (ArraySupport.verts E.run) E.rows v r)
    (ArrayEntries.branchCoord siteCount i x)

/-- Probability of a real terminal and endpoint for a full offer key. -/
def route (v o w d : Expr Γ ℕ) : Expr Γ ℝ :=
  let verts := ArraySupport.verts E.run
  E.coord (ArrayEntries.route verts (ArrayOfferIndex.code E.rows) E.rows v o)
    (ArrayEntries.routeCoord verts w d)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e

variable {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  {row col ev er ei ex eo ew ed : Expr Γ ℕ}

include hE

/-- All three modes agree with the represented point at every typed entry. -/
theorem coord_spec {j : GameSlots.Block G} {i : G.I j}
    (hj : Reads u a z s b row ((GameSlots.blocks G V).key j))
    (hi : Reads u a z s b col ((GameSlots.fiber G e V j).key i)) :
    Reads u a z s b (E.coord row col) (p j i) := by
  let _ : ∀ j, Nonempty (G.I j) :=
    GameProduct.nonempty G.cap G.H.cell (Fin (t+1)) _ (by simpa using hE.h.hcap)
  obtain ⟨w, hw, hm⟩ := hE.weights
  exact ArrayPoint.read_spec (E.fiber_spec hE.h hE.hb hE.hr hE.hrows hj)
    (fun n _ ↦ E.outer.fiber_spec hE.h hE.hb (hE.hr.outer n) (hE.hrows.outer n) (hj.outer n))
    hw hm (ArrayLayout.baseE_spec hE.h.hk ((layout_le _).trans hE.hb) (by decide : 0 < 16))
    (E.stride_spec hE.h hE.hb hE.hr) hj hi

variable {v w d : G.H.Vertex} {r : Fin (t+1)} {x : X} {i : MatrixAtoms.Count G v}

/-- Price sign at the supplied vertex, encoded by `Bool.toNat`. -/
theorem sign_spec {bit : Bool} (hv : Reads u a z s b ev ((V).key v))
    (hbit : Reads u a z s b ei bit.toNat) :
    Reads u a z s b (E.sign ev ei) (GameProduct.sign p v bit) :=
  coord_spec hE (j := .price v) (i := bit) hv hbit

/-- Common row probability, in the input numbering of sites. -/
theorem common_spec (hr : Reads u a z s b er r.val) (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (E.common er ex) (GameProduct.common p r x) :=
  coord_spec hE (j := .common r) (i := x)
    (ArrayEntries.common_spec G e V (ArrayCounts.bounds hE.h)
      ((ArrayGameInput.base_le _).trans hE.h.budget) (E.verts_spec hE.h hE.hb hE.hr) r hr) hx

/-- Count probability at a possible remaining capacity. -/
theorem count_spec (hv : Reads u a z s b ev ((V).key v))
    (hi : Reads u a z s b ei i.val.val) :
    Reads u a z s b (E.count ev ei) (GameProduct.count p v i) :=
  coord_spec hE (j := .count v) (i := i)
    (ArrayEntries.count_spec G e V (ArrayCounts.bounds hE.h)
      ((ArrayGameInput.base_le _).trans hE.h.budget) (E.verts_spec hE.h hE.hb hE.hr)
      hE.hrows v hv) hi

/-- Branch probability, including branches with zero count mass. -/
theorem branch_spec (hv : Reads u a z s b ev ((V).key v)) (hr : Reads u a z s b er r.val)
    (hi : Reads u a z s b ei i.val.val) (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (E.branch ev er ei ex) (GameProduct.branch p v r (i, x)) := by
  have bounds := ArrayCounts.bounds hE.h
  have room := (ArrayGameInput.base_le _).trans hE.h.budget
  exact coord_spec hE (j := .branch v r) (i := (i, x))
    (ArrayEntries.branch_spec G e V bounds room (E.verts_spec hE.h hE.hb hE.hr)
      hE.hrows v r hv hr)
    (ArrayEntries.branchCoord_spec G e V bounds room hE.h.raw.count v r i x hi hx)

/-- Real route probability, one column after the corresponding pair key. -/
theorem route_spec {o : ArrayOfferIndex.Offer t u.k} (hv : Reads u a z s b ev ((V).key v))
    (ho : Reads u a z s b eo ((GameSlots.offer t u.k).key o))
    (hw : Reads u a z s b ew ((V).key w)) (hd : Reads u a z s b ed ((V).key d)) :
    Reads u a z s b (E.route ev eo ew ed) (GameProduct.flow p v o (some (w, d))) := by
  have verts := E.verts_spec hE.h hE.hb hE.hr
  exact coord_spec hE (j := .route v o) (i := some (w, d))
    (ArrayEntries.route_spec G e V (ArrayCounts.bounds hE.h)
      ((ArrayGameInput.base_le _).trans hE.h.budget) verts hE.hrows
      (E.offers_spec hE.h hE.hb hE.hrows) v o hv ho)
    (ArrayEntries.routeCoord_spec G e V verts v o w d hw hd)

end OnlineMetricMatching.PathAllocation.ArrayGamePoint.Env
