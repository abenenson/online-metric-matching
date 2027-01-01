module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayMatrixPacketTests
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomSlots

/-!
# A packet at every occupied matrix address

`packet_spec` decodes either an edge, row and site or an edge, possible count
and test. It needs no information about values stored at unused addresses.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMatrixPacket

open LocalArrays
open LocalArrays.Expr (lit idx ifLE)
open ArraySites (Reads siteCount)
open ArrayGamePoint (Env)
open ArrayAtom (Packet)
open Fintype (card)
open scoped Classical

variable {Γ : Scope}

/-- Number of discrepancy columns per edge. -/
def gapWidth (E : Env Γ) := E.rows.mul siteCount

/-- Address where the dependent count tests start. -/
def boundary (E : Env Γ) := (ArraySupport.edges E.run).size.mul (gapWidth E)

/-- The second range uses the global stride even at vertices with few counts. -/
def packedTests (E : Env Γ) (offset : Expr Γ ℕ) : Packet Γ :=
  let stride := ArrayAtomSlots.matrixWidth E.rows siteCount ArrayGameInput.m
  let tests := (ArrayAtomSlots.tests E.rows siteCount).size
  let col := offset.tail stride
  testPacket E (offset.head stride) (col.head tests) (col.tail tests)

/-- Dispatch by the full physical length of the discrepancy range. -/
def packet (E : Env Γ) (key : Expr Γ ℕ) : Packet Γ :=
  let col := key.tail (gapWidth E)
  .ifLE (boundary E) key (packedTests E (key.sub (boundary E)))
    (gapPacket E (key.head (gapWidth E)) (col.head siteCount) (col.tail siteCount))

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)

local notation "V" => VertexSlots.slots G.H e

variable (hb : budget u.k ≤ b)
include hE hb

private theorem gapWidth_spec : Reads u a z s b (gapWidth E) ((t+1) * card X) :=
  ArrayEntries.readMul hE.hrows hE.h.raw.count
    (ArrayEntries.rows_le G e V (ArrayCounts.bounds hE.h) hb)
    (ArrayEntries.sites_le G e V (ArrayCounts.bounds hE.h) hb)

private theorem gapWidth_le : (t+1) * card X ≤ b := by
  have len := (ArrayCounts.bounds hE.h).tail.trans hb
  rw [GameSlots.tree_size] at len
  omega

theorem boundary_spec : Reads u a z s b (boundary E) ((V).size * ((t+1) * card X)) := by
  have edge := ArraySupport.edges_spec (G := G) hE.h.raw hE.h.hk
    ((ArrayCounts.cells_le _).trans ((ArrayGamePoint.counts_le _).trans hE.hb)) hE.hr
  exact ArrayEntries.readMul edge.size (gapWidth_spec hE hb) edge.bound (gapWidth_le hE hb)

private theorem packedTests_spec {v : MatrixAtoms.Edge G} {i : MatrixAtoms.Count G v.val}
    {j : Fin (t+1) ⊕ X ⊕ Bool} {offset : Expr Γ ℕ}
    (ho : Reads u a z s b offset ((V).key v.val * GameSlots.matrixWidth G +
      (i.val.val * (GameSlots.tests t e).size + (GameSlots.tests t e).key j))) :
    ArrayAtom.Reads u a z s b (packedTests E offset) G.B₂
      (MatrixAtoms.branchAtom G v.val i j) p := by
  have h := ArrayCounts.bounds hE.h
  have width := ArrayAtomSlots.matrixWidth_spec G e V hE.hrows hE.h.raw.count
    hE.h.m_read hE.h.total.le h hb
  have tests := ArrayAtomSlots.tests_spec e hE.hrows hE.h.raw.count (h.tests.trans hb)
  have fits : (GameSlots.counts G v.val).size * (GameSlots.tests t e).size ≤
      GameSlots.matrixWidth G :=
    Nat.mul_le_mul (GameSlots.counts_le_limit G v.val) (by rw [GameSlots.tests_size]; omega)
  have hj := (GameSlots.tests t e).bounded j
  have col := (Slots.row_lt i.val.isLt hj).trans_le fits
  have len := h.penalties.trans hb
  rw [GameSlots.matrix_size] at len
  have room := (Slots.row_lt ((V).bounded v.val) col).le.trans
    ((Nat.le_add_left _ _).trans len)
  obtain ⟨hv, hc⟩ := ArrayEntries.readPair ho width room col (h.testStride.trans hb)
  obtain ⟨hi, ht⟩ := ArrayEntries.readPair hc tests.size (col.le.trans (h.testStride.trans hb))
    hj tests.bound
  exact testPacket_spec hE (v := v) (i := i) (j := j) hv hi ht

/-- Exact coefficient and all packet fields at every typed matrix key. -/
theorem packet_spec {j : MatrixAtoms.Ix G} {key : Expr Γ ℕ}
    (hkey : Reads u a z s b key ((GameSlots.matrix G e V).key j)) :
    ArrayAtom.Reads u a z s b (packet E key) (MatrixAtoms.c G j) (MatrixAtoms.a G j) p := by
  have h := ArrayCounts.bounds hE.h
  have room := h.penalties.trans hb
  rw [GameSlots.matrix_size] at room
  have len : (V).size * ((t+1) * card X) ≤ b := (Nat.le_add_right ..).trans room
  have cut := boundary_spec hE hb
  unfold packet
  rcases j with ⟨v, r, x⟩ | ⟨v, i, j⟩
  · rw [GameSlots.matrix_key_gap] at hkey
    have col := Slots.row_lt r.isLt (e.symm x).isLt
    have lt := Slots.row_lt ((V).bounded v.val) col
    obtain ⟨hv, hc⟩ := ArrayEntries.readPair hkey (gapWidth_spec hE hb)
      (lt.le.trans len) col (gapWidth_le hE hb)
    obtain ⟨hr, hx⟩ := ArrayEntries.readPair hc hE.h.raw.count
      (col.le.trans (gapWidth_le hE hb)) (e.symm x).isLt (ArrayEntries.sites_le G e V h hb)
    exact ArrayAtom.Reads.ifLE_of_not_le cut hkey lt.not_ge
      (gapPacket_spec hE (v := v) (r := r) (x := x) hv hr hx)
  · rw [GameSlots.matrix_key_test] at hkey
    exact ArrayAtom.Reads.ifLE_of_le cut hkey (Nat.le_add_right ..)
      (packedTests_spec hE hb (v := v) (i := i) (j := j) (offsetRead cut hkey len))

end OnlineMetricMatching.PathAllocation.ArrayMatrixPacket
