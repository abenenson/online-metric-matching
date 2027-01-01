module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePoint
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCellsDistance
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.SignCoordinates

/-!
# Reading prices from sign coordinates

`price_spec` sums the signed edge increments on the path to any vertex.
The scan visits occupied keys only. The root contributes zero even when
its sign distribution has nonzero mean.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePrice

open LocalArrays
open LocalArrays.Expr (lit ifLE idx)
open ArraySites (Reads)
open ArrayGamePoint (Env)
open scoped Classical

variable {Γ : Scope} (E : Env Γ)

/-- The incoming edge of `w` contributes precisely on the path to `v`. -/
def increment (v w : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE ArrayRaw.levels (ArrayCells.height w) (lit 0).cast
    (ifLE (ArrayCells.above E.run w v) (lit 0) (lit 0).cast
      (ArrayCells.len w * (E.sign w (lit 1) - E.sign w (lit 0))))

/-- A vertex sum with both signs combined before multiplication by the length. -/
def price (v : Expr Γ ℕ) : Expr Γ ℝ :=
  (ArraySupport.verts E.run).total (ArraySupport.verts E.outer.run)
    (increment E.outer v.outer idx)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e

variable {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  {v w : G.H.Vertex} {ev ew : Expr Γ ℕ}

include hE

/-- The point budget already includes all cell operations. -/
theorem cells_le : ArrayCells.budget u.k ≤ b :=
  (ArrayCounts.cells_le _).trans ((ArrayGamePoint.counts_le _).trans hE.hb)

/-- Each occupied vertex contributes both terms of the sign expansion. -/
theorem increment_spec (hv : Reads u a z s b ev ((V).key v))
    (hw : Reads u a z s b ew ((V).key w)) :
    Reads u a z s b (increment E ev ew)
      (∑ d, G.H.signCoeff v w d * GameProduct.sign p w d) := by
  have c := hE.h.raw
  have ht := ArrayCells.height_spec c hE.h.hk (cells_le hE) hw
  have ha := ArrayCells.above_spec c hE.h.hk (cells_le hE) hE.hr hw hv
  have hl := ArrayCells.len_spec c hE.h.hk (cells_le hE) hw
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  have hp := Env.sign_spec hE hw (bit := true) (ei := lit 1)
    ⟨(ArrayRaw.one_le _).trans c.budget, rfl⟩
  have hm := Env.sign_spec hE hw (bit := false) (ei := lit 0) ⟨Nat.zero_le _, rfl⟩
  have hz : Reads u a z s b (lit 0).cast (0 : ℝ) := ⟨⟨Nat.zero_le _, trivial⟩, Nat.cast_zero⟩
  refine ⟨⟨hn.ok, ht.ok, fun _ ↦ hz.ok, fun _ ↦ ⟨ha.ok, Nat.zero_le _, fun _ ↦ hz.ok,
    fun _ ↦ ⟨hl.ok, ⟨hp.ok, hm.ok, by intro h; cases h⟩, by intro h; cases h⟩⟩⟩, ?_⟩
  change (if ArrayRaw.levels.eval u a z ≤ (ArrayCells.height ew).eval u a z then
      ((lit 0).cast).eval u a z else
    if (ArrayCells.above E.run ew ev).eval u a z ≤ 0 then ((lit 0).cast).eval u a z else
      (ArrayCells.len ew).eval u a z *
        ((E.sign ew (lit 1)).eval u a z - (E.sign ew (lit 0)).eval u a z)) = _
  rw [hn.eval, ht.eval, ha.eval, hz.eval, hl.eval, hp.eval, hm.eval, Fintype.sum_bool]
  by_cases h : G.H.ht w < topLevel u.k + 1 <;> by_cases q : G.H.Above w v <;>
    simp [RouteTree.signCoeff, h, q, ← not_lt, mul_add, sub_eq_add_neg]

/-- Read the exact root-normalized price in any of the point modes. -/
theorem price_spec (hv : Reads u a z s b ev ((V).key v)) :
    Reads u a z s b (price E ev) (G.H.signPrice (GameProduct.sign p) v) := by
  rw [G.H.signPrice_sum]
  refine (E.verts_spec hE.h hE.hb hE.hr).total
    (C' := ArraySupport.verts E.outer.run)
    (fun j _ ↦ E.outer.verts_spec hE.h hE.hb (hE.hr.outer j)) _ ?_
  intro w
  exact increment_spec (hE.outer _) (hv.outer _) (w := w) ⟨trivial, rfl⟩

end OnlineMetricMatching.PathAllocation.ArrayGamePrice
