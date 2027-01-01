module

public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCleanSlots
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayEntriesKeys
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomSlots

/-!
# Code certificates for the product and payoff layouts

`entryFiber` follows the block dispatch and feeds a decoded vertex to the count
layout. `entries` and `atoms` use the same hypothesis on the count family,
including when the ambient scope already contains one or more indices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open SlotCode.Clean (dense)

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {verts edges offers : SlotCode Γ} {counts : Expr Γ ℕ → SlotCode Γ}
  {rows sites m v r o i key : Expr Γ ℕ}

section Entries

theorem blocks (hv : verts.Clean s) (ho : offers.Clean s) (hr : Clean s rows) :
    (ArrayEntries.blocks verts offers counts rows sites m).Clean s :=
  hv.sum ((dense hr).sum (hv.sum ((hv.prod (dense hr)).sum (hv.prod ho))))

theorem entryWidth (hv : verts.Clean s) (hx : Clean s sites) (hm : Clean s m) :
    Clean s (ArrayEntries.entryWidth verts sites m) :=
  ((hm.succ.mul hx.succ).add (hv.size.succ.mul hv.size.succ)).succ.succ

/-- The same adjusted key serves the length and occupancy branches. -/
theorem entryCut {width : Expr Γ ℕ} {first rest : Expr Γ ℕ → SlotCode Γ}
    (hw : Clean s width) (hf : ∀ {j}, Clean s j → (first j).Clean s)
    (hg : ∀ {j}, Clean s j → (rest j).Clean s) (hk : Clean s key) :
    (ArrayEntries.cut width first rest key).Clean s where
  size := hw.ifLE hk (hg (hk.sub hw)).size (hf hk).size
  active hi := hw.ifLE hk ((hg (hk.sub hw)).active hi) ((hf hk).active hi)

/-- Certify all five fibers, including the count-by-site branch. -/
theorem entryFiber (hv : verts.Clean s) (hc : ∀ {j}, Clean s j → (counts j).Clean s)
    (hr : Clean s rows) (hx : Clean s sites) (hk : Clean s key) :
    (ArrayEntries.fiber verts offers counts rows sites m key).Clean s := by
  unfold ArrayEntries.fiber
  refine entryCut hv.size (fun _ ↦ dense (lit 2)) (fun hj ↦ ?_) hk
  refine entryCut hr (fun _ ↦ dense hx) (fun hi ↦ ?_) hj
  refine entryCut hv.size hc (fun hb ↦ ?_) hi
  exact entryCut (hv.size.mul hr) (fun hy ↦ (hc (hy.head hr)).prod (dense hx))
    (fun _ ↦ (hv.prod hv).option) hb

/-- The padded table of all entries uses a single physical stride. -/
theorem entries (hv : verts.Clean s) (ho : offers.Clean s)
    (hc : ∀ {j}, Clean s j → (counts j).Clean s)
    (hr : Clean s rows) (hx : Clean s sites) (hm : Clean s m) :
    (ArrayEntries.entries verts offers counts rows sites m).Clean s :=
  (blocks (counts := counts) (sites := sites) (m := m) hv ho hr).sigma
    (F := ArrayEntries.fiber verts offers counts rows sites m)
    (entryFiber hv hc hr hx) (entryWidth hv hx hm)

theorem entryPrice (hv : Clean s v) : Clean s (ArrayEntries.price v) := hv

theorem entryCommon (hv : verts.Clean s) (hr : Clean s r) :
    Clean s (ArrayEntries.common verts r) := hv.size.add hr

theorem entryCount (h : verts.Clean s) (hr : Clean s rows) (hv : Clean s v) :
    Clean s (ArrayEntries.count verts rows v) := h.size.add (hr.add hv)

theorem entryBranch (h : verts.Clean s) (hw : Clean s rows) (hv : Clean s v) (hr : Clean s r) :
    Clean s (ArrayEntries.branch verts rows v r) :=
  entryCount h hw (h.size.add ((hv.mul hw).add hr))

theorem entryRoute (h : verts.Clean s) (g : offers.Clean s) (hw : Clean s rows)
    (hv : Clean s v) (ho : Clean s o) : Clean s (ArrayEntries.route verts offers rows v o) :=
  entryCount h hw (h.size.add ((h.size.mul hw).add ((hv.mul g.size).add ho)))

theorem branchCoord (hx : Clean s sites) (hi : Clean s i) (hv : Clean s v) :
    Clean s (ArrayEntries.branchCoord sites i v) := (hi.mul hx).add hv

theorem routeCoord (h : verts.Clean s) (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayEntries.routeCoord verts v i) := ((hv.mul h.size).add hi).succ

theorem dummyCoord : Clean s (ArrayEntries.dummyCoord (Γ := Γ)) := lit 0

theorem entryKey (h : verts.Clean s) (hx : Clean s sites) (hm : Clean s m)
    (hv : Clean s v) (hi : Clean s i) : Clean s (ArrayEntries.entryKey verts sites m v i) :=
  (hv.mul (entryWidth h hx hm)).add hi

theorem blockOf (h : verts.Clean s) (hx : Clean s sites) (hm : Clean s m) (hk : Clean s key) :
    Clean s (ArrayEntries.blockOf verts sites m key) := hk.head (entryWidth h hx hm)

theorem coordOf (h : verts.Clean s) (hx : Clean s sites) (hm : Clean s m) (hk : Clean s key) :
    Clean s (ArrayEntries.coordOf verts sites m key) := hk.tail (entryWidth h hx hm)

end Entries

section Atoms

theorem atomTree (he : edges.Clean s) (hr : Clean s rows) (hx : Clean s sites) (hm : Clean s m) :
    (ArrayAtomSlots.tree edges rows sites m).Clean s :=
  (he.prod ((dense hm).sum (dense hm))).sum
    ((dense hx).sum (((dense hr).prod (dense hx)).sum (dense (lit 1))))

theorem atomTests (hr : Clean s rows) (hx : Clean s sites) :
    (ArrayAtomSlots.tests rows sites).Clean s :=
  (dense hr).sum ((dense hx).sum (dense (lit 2)))

theorem matrixWidth (hr : Clean s rows) (hx : Clean s sites) (hm : Clean s m) :
    Clean s (ArrayAtomSlots.matrixWidth rows sites m) :=
  hm.succ.mul (atomTests hr hx).size

theorem atomMatrix (he : edges.Clean s) (hc : ∀ {j}, Clean s j → (counts j).Clean s)
    (hr : Clean s rows) (hx : Clean s sites) (hm : Clean s m) :
    (ArrayAtomSlots.matrix edges counts rows sites m).Clean s :=
  (he.prod ((dense hr).prod (dense hx))).sum
    (he.sigma (F := fun j ↦ (counts j).prod (ArrayAtomSlots.tests rows sites))
      (fun hj ↦ (hc hj).prod (atomTests hr hx)) (matrixWidth hr hx hm))

theorem flowRow (hv : verts.Clean s) (ho : offers.Clean s) (hx : Clean s sites) :
    (ArrayAtomSlots.flowRow verts offers sites).Clean s :=
  (ho.prod (hv.sum (dense hx))).sum (ho.sum hv)

theorem atomFlow (hv : verts.Clean s) (he : edges.Clean s) (ho : offers.Clean s)
    (hx : Clean s sites) : (ArrayAtomSlots.flow verts edges offers sites).Clean s :=
  he.prod (flowRow hv ho hx)

/-- Combine the tree, matrix and flow occupancy tests. -/
theorem atoms (hv : verts.Clean s) (he : edges.Clean s) (ho : offers.Clean s)
    (hc : ∀ {j}, Clean s j → (counts j).Clean s)
    (hr : Clean s rows) (hx : Clean s sites) (hm : Clean s m) :
    (ArrayAtomSlots.atoms verts edges offers counts rows sites m).Clean s :=
  (atomTree he hr hx hm).sum ((atomMatrix he hc hr hx hm).sum (atomFlow hv he ho hx))

end Atoms
end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
