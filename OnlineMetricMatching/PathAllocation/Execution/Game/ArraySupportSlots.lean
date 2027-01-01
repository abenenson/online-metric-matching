module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCellsKeys
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCodeBasic
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlots

/-!
# Occupied vertex and edge addresses

Both arrays keep the full rectangle. The edge guard removes the root without
renumbering any of the other occupied cells.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySupport

open LocalArrays
open ArraySites (Reads)

variable {Γ : Scope}

/-- All occupied cells, including the root. -/
def verts (run : Expr Γ ℕ) : SlotCode Γ := ⟨ArrayCells.size, ArrayCells.active run⟩

/-- Incoming edges, indexed by their lower endpoints. -/
def edges (run : Expr Γ ℕ) : SlotCode Γ := ⟨ArrayCells.size, ArrayCells.nonroot run⟩

variable {X : Type} [Fintype X] [Nonempty X] {u : Input} {a : Mem} {z : Γ.Val}
  {s b : ℕ} {e : Fin (Fintype.card X) ≃ X} {run : Fin 2} {r : Expr Γ ℕ}
  {D : SiteMetric X} {Ω : Tape X (topLevel u.k + 1)}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω

private theorem classicalBit {i : Expr Γ ℕ} {p : Prop} [Decidable p]
    (h : Reads u a z s b i (if p then 1 else 0)) :
    Reads u a z s b i (@ite ℕ p (Classical.propDecidable p) 1 0) := by
  rw [Subsingleton.elim (Classical.propDecidable p) (inferInstance : Decidable p)]
  exact h

/-- The vertex guard detects exactly the image of the vertex key. -/
theorem verts_spec (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k)
    (hb : ArrayCells.budget u.k ≤ b) (hr : Reads u a z s b r run.val) :
    (verts r).Spec (VertexSlots.slots T e) u a z s b where
  size := ArrayCells.size_spec c hb
  bound := ArrayCells.size_le c hk hb
  active hi hj := classicalBit (ArrayCells.active_spec c hk hb hr hi hj)

/-- The edge guard detects exactly the occupied addresses below the root row. -/
theorem nonroot_spec (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k)
    (hb : ArrayCells.budget u.k ≤ b) (hr : Reads u a z s b r run.val) :
    (edges r).Spec (VertexSlots.nonroot T e) u a z s b where
  size := ArrayCells.size_spec c hb
  bound := ArrayCells.size_le c hk hb
  active hi hj := classicalBit (ArrayCells.nonroot_spec c hk hb hr hi hj)

/-- The game's edge set is the same restriction, expressed using tree membership. -/
theorem edges_spec [MetricSpace X] {t : ℕ}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (c : ArrayRaw.Context u b e G.D run G.ω) (hk : 1 ≤ u.k)
    (hb : ArrayCells.budget u.k ≤ b) (hr : Reads u a z s b r run.val) :
    (edges r).Spec (GameSlots.edge G (VertexSlots.slots G.H e)) u a z s b := by
  apply (nonroot_spec c hk hb hr).transport
  · rfl
  intro j
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    exact ⟨⟨v, G.H.mem_edges.mpr hv⟩, h⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    exact ⟨⟨v, G.H.mem_edges.mp hv⟩, h⟩

end OnlineMetricMatching.PathAllocation.ArraySupport
