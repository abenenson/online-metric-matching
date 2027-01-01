module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportTests
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput

/-!
# Terminal and endpoint tests

`belowLive` scans the support in site coordinates. At height zero its positive
answers are precisely the live leaves. `allowed` also handles an empty subtree,
where the terminal itself is the unique permitted endpoint.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySupport

open LocalArrays
open LocalArrays.Expr (lit idx)
open ArrayCells (height above)
open ArraySites (Reads siteCount)
open scoped Classical

variable {Γ : Scope}

/-- Descend by the prescribed number of levels, stopping at zero. -/
def terminal (run v t : Expr Γ ℕ) :=
  both (above run v t) (same (height t) ((height v).sub Expr.depth))

/-- Count live sites in the cell and test for a positive count. -/
def belowLive (run t : Expr Γ ℕ) :=
  strict (lit 0) (Expr.sumNSlots siteCount (lit 1)
    (both (ArrayGameInput.live idx) (ArrayCells.cell run.outer t.outer idx)))

/-- A supported endpoint is itself a leaf. -/
def supported (run d : Expr Γ ℕ) :=
  both (same (height d) (lit 0)) (belowLive run d)

/-- A live descendant may receive the jump. Otherwise stop at the terminal. -/
def allowed (run v t d : Expr Γ ℕ) :=
  both (terminal run v t) (either (both (supported run d) (above run t d))
    (both (same d t) (invert (belowLive run t))))

variable {X : Type} [Fintype X] [Nonempty X] {u : Input} {a : Mem} {z : Γ.Val}
  {s b : ℕ} {e : Fin (Fintype.card X) ≃ X} {run : Fin 2} {r i j l : Expr Γ ℕ}
  {D : SiteMetric X} {Ω : Tape X (topLevel u.k + 1)}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω

/-- The terminal guard needs no inventory information. -/
theorem terminal_raw (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k)
    (hb : budget u.k ≤ b) (hr : Reads u a z s b r run.val) {v t : (T).Vertex}
    (hi : Reads u a z s b i ((VertexSlots.slots T e).key v))
    (hj : Reads u a z s b j ((VertexSlots.slots T e).key t)) :
    Reads u a z s b (terminal r i j)
      (if t ∈ (T).terminals (SampleTree.depth u.k) v then 1 else 0) := by
  have hv := ArrayCells.height_spec c hk (cells_le hb) hi
  have ht := ArrayCells.height_spec c hk (cells_le hb) hj
  have sub : Reads u a z s b ((height i).sub Expr.depth)
      ((T).ht v - SampleTree.depth u.k) :=
    ⟨⟨hv.ok, Expr.depth_ok (scales_le hb), Expr.depth_le.trans (scales_le hb)⟩,
      congrArg₂ Nat.sub hv.eval Expr.depth_eval⟩
  exact SlotCode.readBit (T).mem_terminals.symm
    (both_spec (ArrayCells.above_spec c hk (cells_le hb) hr hi hj) (same_spec hb ht sub))

omit [Fintype X] [Nonempty X] in
private theorem mem_support {C : Type} {N : ℕ} {H : RouteTree X C N}
    {S : Finset X} {w : H.Vertex} :
    w ∈ H.support S ↔ ∃ x ∈ S, H.leaf x = w := Finset.mem_image

variable [MetricSpace X] {n : ℕ}
  {G : SampleGame.Data X (Fin (n+1)) (topLevel u.k) u.k}
  (c : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
  (hr : Reads u a z s b r run.val) {v t d : G.H.Vertex}

local notation "V" => VertexSlots.slots G.H e

include c hb hr

/-- The exact terminal bit at any pair of vertex keys. -/
theorem terminal_spec (hi : Reads u a z s b i ((V).key v))
    (hj : Reads u a z s b j ((V).key t)) :
    Reads u a z s b (terminal r i j)
      (if t ∈ G.H.terminals (SampleTree.depth u.k) v then 1 else 0) :=
  terminal_raw c.raw c.hk hb hr hi hj

/-- Site enumeration detects exactly the supported leaves below a vertex. -/
theorem belowLive_spec (hj : Reads u a z s b j ((V).key t)) :
    Reads u a z s b (belowLive r j)
      (if ∃ d ∈ G.H.support G.S, G.H.Above t d then 1 else 0) := by
  let L := G.S.filter (G.H.cell t)
  have count : Reads u a z s b (Expr.sumNSlots siteCount (lit 1)
      (both (ArrayGameInput.live idx) (ArrayCells.cell r.outer j.outer idx))) L.card := by
    refine count_spec (Slots.sites e.symm) L (C := SlotCode.dense siteCount)
      hb c.raw.count (fun _ ↦ SlotCode.Spec.sites _ c.raw.count
        (ArrayCells.count_le c.raw (cells_le hb)) (c.hk.trans (Expr.budget_size (scales_le hb)))) ?_
    intro x
    have hx : Reads u a (Γ := Γ.indexed) (z, (e.symm x).val) s b idx (e.symm x).val :=
      ⟨trivial, rfl⟩
    have cell := ArrayCells.cell_spec c.raw c.hk (cells_le hb) (hr.outer _) (hj.outer _) hx
    rw [Equiv.apply_symm_apply] at cell
    exact SlotCode.readBit Finset.mem_filter.symm (both_spec (c.live_read hx) cell)
  refine SlotCode.readBit ?_ (strict_spec hb zero count)
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hx
    exact ⟨G.H.leaf x, mem_support.mpr ⟨x, hs, rfl⟩, ht⟩
  · rintro ⟨d, hd, ht⟩
    obtain ⟨x, hx, rfl⟩ := mem_support.mp hd
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩⟩

/-- A live leaf below a height-zero cell must coincide with that cell. -/
theorem supported_spec (hl : Reads u a z s b l ((V).key d)) :
    Reads u a z s b (supported r l) (if d ∈ G.H.support G.S then 1 else 0) := by
  have hd := ArrayCells.height_spec c.raw c.hk (cells_le hb) hl
  refine SlotCode.readBit ?_ (both_spec (same_spec hb hd zero) (belowLive_spec c hb hr hl))
  constructor
  · rintro ⟨hz, w, hw, ha⟩
    obtain ⟨x, _, rfl⟩ := mem_support.mp hw
    rwa [G.H.above_unique ha (G.H.above_self _) (hz.trans (G.H.ht_leaf x).symm)]
  · intro hd
    refine ⟨?_, d, hd, G.H.above_self _⟩
    obtain ⟨x, _, rfl⟩ := mem_support.mp hd
    exact G.H.ht_leaf x

/-- The exact fixed route test, including the dead terminal alternative. -/
theorem allowed_spec (hi : Reads u a z s b i ((V).key v))
    (hj : Reads u a z s b j ((V).key t)) (hl : Reads u a z s b l ((V).key d)) :
    Reads u a z s b (allowed r i j l)
      (if ((FlowAtoms.fixed G).routes v).allowed t d then 1 else 0) := by
  have eq := SlotCode.readBit (V).injective.eq_iff (same_spec hb hl hj)
  have direct := both_spec (supported_spec c hb hr hl)
    (ArrayCells.above_spec c.raw c.hk (cells_le hb) hr hj hl)
  have stop := both_spec eq (invert_spec hb (belowLive_spec c hb hr hj))
  have h := both_spec (terminal_spec c hb hr hi hj) (either_spec hb direct stop)
  refine ⟨h.ok, h.eval.trans ?_⟩
  split
  · next hp =>
    exact (ite_eq_left (show ((FlowAtoms.fixed G).routes v).allowed t d from hp)).symm
  · next hp =>
    exact (ite_eq_right (show ¬((FlowAtoms.fixed G).routes v).allowed t d from hp)).symm

end OnlineMetricMatching.PathAllocation.ArraySupport
