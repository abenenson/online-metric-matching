module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayCounts
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayEntries
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayLayout
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferIndex
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayPoint
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportSlots

/-!
# Storage for coordinates of a sampled game

The block, fiber and entry readers depend only on the game inputs. In particular
`Env.entries_spec` applies before the first fill. `Env.Spec` additionally describes
a point obtained from the weights in the first real slice.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePoint

open LocalArrays
open ArraySites (Reads siteCount)

/-- Joint budget for cell counts, full offers and the weight table base. -/
def budget (k : ℕ) :=
  ArrayCounts.budget k + ArrayOfferIndex.budget k + ArrayLayout.budget k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  (ArrayCounts.budget_poly.add ArrayOfferIndex.budget_poly).add ArrayLayout.budget_poly

theorem counts_le (k : ℕ) : ArrayCounts.budget k ≤ budget k :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem offers_le (k : ℕ) : ArrayOfferIndex.budget k ≤ budget k :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem layout_le (k : ℕ) : ArrayLayout.budget k ≤ budget k := Nat.le_add_left ..

/-- Expressions shared by all projections, in the caller's scope. -/
structure Env (Γ : Scope) where
  run : Expr Γ ℕ
  rows : Expr Γ ℕ
  mode : ArrayPoint.Mode Γ

namespace Env

variable {Γ : Scope} (E : Env Γ)

/-- Lift all three inputs across one new summation index. -/
def outer : Env Γ.indexed := ⟨E.run.outer, E.rows.outer, E.mode.outer⟩

/-- Addresses of the five consecutive block families. -/
def blocks : SlotCode Γ :=
  ArrayEntries.blocks (ArraySupport.verts E.run) (ArrayOfferIndex.code E.rows)
    (ArrayCounts.counts E.run E.rows) E.rows siteCount ArrayGameInput.m

/-- Column layout selected by the physical block key. -/
def fiber (key : Expr Γ ℕ) : SlotCode Γ :=
  ArrayEntries.fiber (ArraySupport.verts E.run) (ArrayOfferIndex.code E.rows)
    (ArrayCounts.counts E.run E.rows) E.rows siteCount ArrayGameInput.m key

/-- All entries in row-major order, retaining inactive slots. -/
def entries : SlotCode Γ :=
  ArrayEntries.entries (ArraySupport.verts E.run) (ArrayOfferIndex.code E.rows)
    (ArrayCounts.counts E.run E.rows) E.rows siteCount ArrayGameInput.m

/-- Physical distance between successive blocks. -/
def stride : Expr Γ ℕ :=
  ArrayEntries.entryWidth (ArraySupport.verts E.run) siteCount ArrayGameInput.m

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e

/-- The point and the table agree at typed keys. No inactive cell is constrained. -/
structure Spec (u : Input) (a : Mem) (z : Γ.Val) (s b : ℕ) (e : Fin (Fintype.card X) ≃ X)
    (run : Fin 2) (G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k)
    (p : Updates.Point G.I) : Prop where
  h : ArrayGameInput.Context u a s b e run G
  hb : budget u.k ≤ b
  hr : Reads u a z s b E.run run.val
  hrows : Reads u a z s b E.rows (t+1)
  hp : Updates.IsPoint p
  weights : ∃ w, ArrayPoint.Weights (GameSlots.blocks G (VertexSlots.slots G.H e))
      (GameSlots.fiber G e (VertexSlots.slots G.H e)) w a (ArrayLayout.base u.k 0)
      (GameSlots.entryWidth G (VertexSlots.slots G.H e)) b ∧
    ArrayPoint.Mode.Spec (GameSlots.blocks G (VertexSlots.slots G.H e))
      (GameSlots.fiber G e (VertexSlots.slots G.H e)) w u a z s b E.mode p

/-- The same point is available inside every summand. -/
theorem Spec.outer {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
    (n : ℕ) : E.outer.Spec u a (z, n) s b e run G p := by
  obtain ⟨w, hw, hm⟩ := hE.weights
  exact ⟨hE.h, hE.hb, hE.hr.outer n, hE.hrows.outer n, hE.hp, w, hw, hm.outer n⟩

variable (h : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
  (hr : Reads u a z s b E.run run.val) (hrows : Reads u a z s b E.rows (t+1))

include h hb hr

theorem verts_spec : (ArraySupport.verts E.run).Spec V u a z s b :=
  ArraySupport.verts_spec h.raw h.hk ((ArrayCounts.cells_le _).trans
    ((counts_le _).trans hb)) hr

/-- The common stride is independent of the current mode and row count. -/
theorem stride_spec : Reads u a z s b E.stride (GameSlots.entryWidth G V) :=
  ArrayEntries.entryWidth_spec G e V (ArrayCounts.bounds h)
    ((ArrayGameInput.base_le _).trans h.budget) (E.verts_spec h hb hr)
    h.raw.count h.m_read h.total.le

include hrows

omit hr in
theorem offers_spec : (ArrayOfferIndex.code E.rows).Spec (GameSlots.offer t u.k) u a z s b :=
  ArrayOfferIndex.code_spec ((offers_le _).trans hb)
    (h.hcap.trans (h.total.le.trans h.small)) hrows

/-- Block membership uses the actual vertex and offer layouts. -/
theorem blocks_spec : E.blocks.Spec (GameSlots.blocks G V) u a z s b :=
  ArrayEntries.blocks_spec G e V (ArrayCounts.bounds h) ((ArrayGameInput.base_le _).trans h.budget)
    (E.verts_spec h hb hr) (E.offers_spec h hb hrows) hrows

/-- A typed block key selects its actual dependent fiber. -/
theorem fiber_spec {j : GameSlots.Block G} {key : Expr Γ ℕ}
    (hj : Reads u a z s b key ((GameSlots.blocks G V).key j)) :
    (E.fiber key).Spec (GameSlots.fiber G e V j) u a z s b :=
  ArrayEntries.fiber_spec G e V (ArrayCounts.bounds h) ((ArrayGameInput.base_le _).trans h.budget)
    (E.verts_spec h hb hr)
    (fun v _ ↦ ArrayCounts.counts_spec h ((counts_le _).trans hb) (v := v) hr hrows)
    hrows h.raw.count j hj

/-- The initial and subsequent fills can test entries without reading weights. -/
theorem entries_spec : E.entries.Spec (GameSlots.entries G e V) u a z s b :=
  ArrayEntries.entries_spec G e V (E.verts_spec h hb hr) (E.offers_spec h hb hrows)
    (fun v _ ↦ ArrayCounts.counts_spec h ((counts_le _).trans hb) (v := v) hr hrows)
    hrows h.raw.count h.m_read h.hk h.raw.sites_le (ArrayCounts.vertex_size_le h)
    h.hcap h.total h.small ((ArrayGameInput.base_le _).trans h.budget)

end Env
end OnlineMetricMatching.PathAllocation.ArrayGamePoint
