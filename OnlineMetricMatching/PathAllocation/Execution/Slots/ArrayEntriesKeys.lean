module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayEntries

/-!
# Reading and writing typed product addresses

The five block constructors return physical row numbers. The joint count-site
and optional pair constructors supply columns. `entryKey_spec` packs the two
numbers and `decode_spec` recovers them from any expression for a typed entry.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEntries

open LocalArrays
open LocalArrays.Expr (ifLE lit)
open ArraySites (Reads)
open Fintype (card)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- Prices occupy the first range. -/
def price (v : Expr Γ ℕ) := v

/-- One common law per row. -/
def common (verts : SlotCode Γ) (r : Expr Γ ℕ) := verts.size.add r

/-- One count law per vertex. -/
def count (verts : SlotCode Γ) (rows v : Expr Γ ℕ) := verts.size.add (rows.add v)

/-- The branch range is indexed by vertex and row. -/
def branch (verts : SlotCode Γ) (rows v r : Expr Γ ℕ) :=
  count verts rows (verts.size.add ((v.mul rows).add r))

/-- Route blocks follow the entire physical branch range. -/
def route (verts offers : SlotCode Γ) (rows v o : Expr Γ ℕ) :=
  count verts rows (verts.size.add ((verts.size.mul rows).add ((v.mul offers.size).add o)))

/-- Column in a count-by-site branch. -/
def branchCoord (sites i x : Expr Γ ℕ) := (i.mul sites).add x

/-- A real route follows the dummy column. -/
def routeCoord (verts : SlotCode Γ) (w y : Expr Γ ℕ) :=
  ((w.mul verts.size).add y).succ

/-- Column reserved for the missing route. -/
def dummyCoord : Expr Γ ℕ := lit 0

/-- Pack a block key and a key local to that block. -/
def entryKey (verts : SlotCode Γ) (sites m p i : Expr Γ ℕ) :=
  (p.mul (entryWidth verts sites m)).add i

/-- Recover the block key by division. -/
def blockOf (verts : SlotCode Γ) (sites m key : Expr Γ ℕ) :=
  key.head (entryWidth verts sites m)

/-- Recover the coordinate key by remainder. -/
def coordOf (verts : SlotCode Γ) (sites m key : Expr Γ ℕ) :=
  key.tail (entryWidth verts sites m)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t k : ℕ}
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)
  {verts offers : SlotCode Γ}
  {rows sites m : Expr Γ ℕ}
  {j l : Expr Γ ℕ}

local notation "Row" => Fin (t+1)
local notation "Offer" => SampleMenu.O Row (topLevel k) k

theorem price_spec (v : G.H.Vertex) (hj : Reads u a z s b j (V.key v)) :
    Reads u a z s b (price j) ((GameSlots.blocks G V).key (.price v)) := hj

variable (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b)
  (hv : verts.Spec V u a z s b) (hr : Reads u a z s b rows (t+1))

include h hb hv in
theorem common_spec (r : Row) (hj : Reads u a z s b j r.val) :
    Reads u a z s b (common verts j) ((GameSlots.blocks G V).key (.common r)) :=
  readAdd hv.size hj (r.isLt.le.trans (rows_le G e V h hb))

include h hb hv hr in
theorem count_spec (v : G.H.Vertex) (hj : Reads u a z s b j (V.key v)) :
    Reads u a z s b (count verts rows j) ((GameSlots.blocks G V).key (.count v)) := by
  have room := ((GameSlots.blocks G V).bounded (.count v)).le.trans (h.rows.trans hb)
  rw [GameSlots.blocks_key_count] at room ⊢
  exact readAdd hv.size (readAdd hr hj ((V.bounded v).le.trans hv.bound)) (by omega)

include h hb hv hr in
theorem branch_spec (v : G.H.Vertex) (r : Row)
    (hj : Reads u a z s b j (V.key v)) (hl : Reads u a z s b l r.val) :
    Reads u a z s b (branch verts rows j l) ((GameSlots.blocks G V).key (.branch v r)) := by
  have room := ((GameSlots.blocks G V).bounded (.branch v r)).le.trans (h.rows.trans hb)
  rw [GameSlots.blocks_key_branch] at room ⊢
  have rb := rows_le G e V h hb
  have offset := readMul hj hr ((V.bounded v).le.trans hv.bound) rb
  have pair := readAdd offset hl (r.isLt.le.trans rb)
  exact readAdd hv.size (readAdd hr (readAdd hv.size pair (by omega)) (by omega)) (by omega)

include h hb hv hr in
theorem route_spec (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (v : G.H.Vertex) (o : Offer)
    (hj : Reads u a z s b j (V.key v)) (hl : Reads u a z s b l ((GameSlots.offer t k).key o)) :
    Reads u a z s b (route verts offers rows j l)
      ((GameSlots.blocks G V).key (.route v o)) := by
  have room := ((GameSlots.blocks G V).bounded (.route v o)).le.trans (h.rows.trans hb)
  rw [GameSlots.blocks_key_route] at room ⊢
  have offset := readMul hj ho.size ((V.bounded v).le.trans hv.bound) ho.bound
  have pair := readAdd offset hl (((GameSlots.offer t k).bounded o).le.trans ho.bound)
  have len := readMul hv.size hr hv.bound (rows_le G e V h hb)
  have suffix := readAdd len pair (by omega)
  exact readAdd hv.size (readAdd hr (readAdd hv.size suffix (by omega)) (by omega)) (by omega)

variable (hs : Reads u a z s b sites (card X)) (hm : Reads u a z s b m G.m)
  (cap : ∑ x, G.cap x ≤ G.m)

include h hb hs in
theorem branchCoord_spec (v : G.H.Vertex) (r : Row) (i : MatrixAtoms.Count G v) (x : X)
    (hj : Reads u a z s b j i.val.val) (hl : Reads u a z s b l (e.symm x).val) :
    Reads u a z s b (branchCoord sites j l)
      ((GameSlots.fiber G e V (.branch v r)).key (i, x)) := by
  have ib := ((GameSlots.counts G v).bounded i).le.trans ((h.count v).trans hb)
  have xb := sites_le G e V h hb
  exact readAdd (readMul hj hs ib xb) hl ((e.symm x).isLt.le.trans xb)

include hv in
theorem routeCoord_spec (v : G.H.Vertex) (o : Offer) (w y : G.H.Vertex)
    (hj : Reads u a z s b j (V.key w)) (hl : Reads u a z s b l (V.key y)) :
    Reads u a z s b (routeCoord verts j l)
      ((GameSlots.fiber G e V (.route v o)).key (some (w, y))) := by
  have offset := readMul hj hv.size ((V.bounded w).le.trans hv.bound) hv.bound
  exact readSucc (readAdd offset hl ((V.bounded y).le.trans hv.bound))

theorem dummyCoord_spec (v : G.H.Vertex) (o : Offer) :
    Reads u a z s b dummyCoord ((GameSlots.fiber G e V (.route v o)).key none) :=
  ⟨Nat.zero_le _, rfl⟩

section Entry
include h hb hv hs hm cap

theorem entryKey_spec (p : GameSlots.Block G) (i : G.I p)
    (hp : Reads u a z s b j ((GameSlots.blocks G V).key p))
    (hi : Reads u a z s b l ((GameSlots.fiber G e V p).key i)) :
    Reads u a z s b (entryKey verts sites m j l) ((GameSlots.entries G e V).key ⟨p, i⟩) := by
  have w := entryWidth_spec G e V h hb hv hs hm cap
  have pb := ((GameSlots.blocks G V).bounded p).le.trans (h.rows.trans hb)
  have ib := ((GameSlots.fiber G e V p).bounded i).le.trans ((h.columns p).trans hb)
  exact readAdd (readMul hp w pb (h.stride.trans hb)) hi ib

/-- A typed full address supplies both parts, even for non-dense vertex keys. -/
theorem decode_spec (p : GameSlots.Block G) (i : G.I p)
    (hj : Reads u a z s b j ((GameSlots.entries G e V).key ⟨p, i⟩)) :
    Reads u a z s b (blockOf verts sites m j) ((GameSlots.blocks G V).key p) ∧
    Reads u a z s b (coordOf verts sites m j) ((GameSlots.fiber G e V p).key i) := by
  have w := entryWidth_spec G e V h hb hv hs hm cap
  have len := ((GameSlots.entries G e V).bounded ⟨p, i⟩).le.trans (h.product.trans hb)
  have col := ((GameSlots.fiber G e V p).bounded i).trans_le (GameSlots.fiber_le G e V p)
  rw [GameSlots.entries_key] at hj len
  exact readPair hj w len col (h.stride.trans hb)

theorem blockOf_spec (p : GameSlots.Block G) (i : G.I p)
    (hj : Reads u a z s b j ((GameSlots.entries G e V).key ⟨p, i⟩)) :
    Reads u a z s b (blockOf verts sites m j) ((GameSlots.blocks G V).key p) :=
  (decode_spec G e V h hb hv hs hm cap p i hj).1

theorem coordOf_spec (p : GameSlots.Block G) (i : G.I p)
    (hj : Reads u a z s b j ((GameSlots.entries G e V).key ⟨p, i⟩)) :
    Reads u a z s b (coordOf verts sites m j) ((GameSlots.fiber G e V p).key i) :=
  (decode_spec G e V h hb hv hs hm cap p i hj).2

end Entry

end OnlineMetricMatching.PathAllocation.ArrayEntries
