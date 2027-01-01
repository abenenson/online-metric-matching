module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportAllowed

/-!
# Lost ancestors and route discounts

`lost_spec` counts the dead strict nonroot ancestors of any vertex. The same
count supplies the exponent for `discount_spec` and `factor_spec`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySupport

open LocalArrays
open LocalArrays.Expr (lit idx)
open ArrayCells (height above)
open ArraySites (Reads)
open scoped Classical

variable {Γ : Scope}

/-- A lost ancestor is dead, strictly higher than the vertex and below the root. -/
def lostAt (run v w : Expr Γ ℕ) :=
  both (both (strict (height w) ArrayRaw.levels) (invert (belowLive run w)))
    (both (above run w v) (strict (height v) (height w)))

/-- Skip holes before evaluating the ancestor test. -/
def lost (run v : Expr Γ ℕ) :=
  Expr.sumNSlots (verts run).size ((verts run.outer).active idx) (lostAt run.outer v.outer idx)

/-- Discount applied to the tail reward. -/
def discount (run v : Expr Γ ℕ) := Expr.rho.powR (lost run v)

/-- Coefficient of routed flow, including its discount. -/
def factor (run v : Expr Γ ℕ) := (lit 8).cast * Expr.beta * discount run v

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {u : Input} {a : Mem}
  {z : Γ.Val} {s b n : ℕ} {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (n+1)) (topLevel u.k) u.k}
  (c : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
  {r i j : Expr Γ ℕ} (hr : Reads u a z s b r run.val) {v w : G.H.Vertex}

local notation "V" => VertexSlots.slots G.H e

include c hb hr

/-- Membership at an occupied address, including the negative test at the root. -/
theorem lostAt_spec (hi : Reads u a z s b i ((V).key v))
    (hj : Reads u a z s b j ((V).key w)) :
    Reads u a z s b (lostAt r i j) (if w ∈ G.H.lost G.S v then 1 else 0) := by
  have hv := ArrayCells.height_spec c.raw c.hk (cells_le hb) hi
  have hw := ArrayCells.height_spec c.raw c.hk (cells_le hb) hj
  have dead := both_spec (strict_spec hb hw (ArrayRaw.levels_spec c.raw.budget))
    (invert_spec hb (belowLive_spec c hb hr hj))
  have ancestor := both_spec (ArrayCells.above_spec c.raw c.hk (cells_le hb) hr hj hi)
    (strict_spec hb hv hw)
  refine SlotCode.readBit ?_ (both_spec dead ancestor)
  simp only [RouteTree.lost, RouteTree.dead, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of lost ancestors at an arbitrary vertex key. -/
theorem lost_spec (hi : Reads u a z s b i ((V).key v)) :
    Reads u a z s b (lost r i) (G.H.lost G.S v).card := by
  have h := verts_spec c.raw c.hk (cells_le hb) hr
  refine count_spec (V) (G.H.lost G.S v) (C := verts r.outer) hb h.size
    (fun p ↦ verts_spec c.raw c.hk (cells_le hb) (hr.outer p)) ?_
  exact fun w ↦ lostAt_spec c hb (hr.outer _) (hi.outer _) (j := idx) (w := w) ⟨trivial, rfl⟩

/-- The power loop fits because distinct ancestors occupy distinct addresses. -/
theorem discount_spec (hi : Reads u a z s b i ((V).key v)) :
    Reads u a z s b (discount r i) (TreeAtoms.discount G v) := by
  have count := lost_spec c hb hr hi
  have bound : (G.H.lost G.S v).card ≤ (V).size := by
    rw [← Finset.card_range (V).size]
    exact Finset.card_le_card_of_injOn (V).key
      (fun w _ ↦ Finset.mem_range.mpr ((V).bounded w)) (V).injective.injOn
  have room := bound.trans (verts_spec c.raw c.hk (cells_le hb) hr).bound
  refine ⟨⟨c.hk.trans (Expr.budget_size (scales_le hb)), Expr.rho_ok (scales_le hb),
    count.ok, count.eval.trans_le room⟩, ?_⟩
  change Expr.rho.eval u a z ^ (lost r i).eval u a z = _
  rw [Expr.rho_eval, count.eval]
  rfl

/-- The fixed state's count field reduces to the same lost set cardinality. -/
theorem factor_spec (hi : Reads u a z s b i ((V).key v)) :
    Reads u a z s b (factor r i) (FlowAtoms.factor G v) := by
  have h := discount_spec c hb hr hi
  have eight := (by decide : 8 ≤ 512).trans (Expr.budget_const (scales_le hb))
  refine ⟨⟨⟨⟨eight, trivial⟩, Expr.beta_ok (scales_le hb), by intro e; cases e⟩,
    h.ok, by intro e; cases e⟩, ?_⟩
  change (↑(8 : ℕ) : ℝ) * Expr.beta.eval u a z * (discount r i).eval u a z = _
  rw [Nat.cast_ofNat, Expr.beta_eval, h.eval]
  rfl

end OnlineMetricMatching.PathAllocation.ArraySupport
