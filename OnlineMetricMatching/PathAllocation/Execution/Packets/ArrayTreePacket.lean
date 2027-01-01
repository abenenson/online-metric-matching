module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomPacket
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomSlots
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayCharge
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePriceReply
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupport
import OnlineMetricMatching.PathAllocation.Solver.GameProductSize

/-!
# Tree atoms at a sampled game point

The two threshold families share a scan of possible count addresses. The other
slots hold inventory, row charges and the service slope. Only the last slot
uses the reply site. Each decoder runs inside its own branch of the layout.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayTreePacket

open LocalArrays
open LocalArrays.Expr (idx lit ifLE rewardLit)
open ArraySites (Reads siteCount)
open ArrayGamePoint (Env)
open ArrayAtom (Packet)
open ArrayGameInput (m)
open Fintype (card)

def budget (k : ℕ) := ArraySupport.budget k + ArrayCharge.budget k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  ArraySupport.budget_poly.add ArrayCharge.budget_poly

variable {Γ : Scope} (E : Env Γ)

/-- A count contributes precisely when it exceeds the threshold. -/
def prob (v i : Expr Γ ℕ) : Expr Γ ℝ :=
  (ArrayCounts.counts E.run E.rows v).total
    (ArrayCounts.counts E.outer.run E.outer.rows v.outer)
    (ifLE idx i.outer (rewardLit 0) (E.outer.count v.outer idx))

def inc (v : Expr Γ ℕ) : Expr Γ ℝ := E.sign v (lit 1) - E.sign v (lit 0)

def inventory (x : Expr Γ ℕ) : Expr Γ ℝ :=
  rewardLit 0 - ArrayGameInput.z x * ArrayGamePrice.price E (ArrayGamePrice.leaf E x)

def cost (r x : Expr Γ ℕ) : Expr Γ ℝ :=
  rewardLit 0 - E.common r x * ArrayCharge.charge E.run r x

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

section
variable {A B : Expr Γ ℝ} {x y : ℝ}

private theorem times (hx : Reads u a z s b A x) (hy : Reads u a z s b B y) :
    Reads u a z s b (A * B) (x * y) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hx.eval hy.eval⟩

private theorem minus (hx : Reads u a z s b A x) (hy : Reads u a z s b B y) :
    Reads u a z s b (A - B) (x - y) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· - ·) hx.eval hy.eval⟩

private theorem neg (hx : Reads u a z s b A x) :
    Reads u a z s b (rewardLit 0 - A) (-x) := by
  simpa only [zero_sub] using minus ArrayAtom.zero_read hx

private theorem dropOffset {key width : Expr Γ ℕ} {i n : ℕ}
    (hk : Reads u a z s b key (n + i)) (hw : Reads u a z s b width n) (hn : n ≤ b) :
    Reads u a z s b (key - width) i :=
  ⟨⟨hk.ok, hw.ok, hw.eval.trans_le hn⟩,
    (congrArg₂ Nat.sub hk.eval hw.eval).trans (Nat.add_sub_cancel_left n i)⟩
end

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {e : Fin (card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  {v : G.H.Vertex} {i : Fin G.m} {r : Fin (t+1)} {x : X}
  {ev ei er ex : Expr Γ ℕ}

local notation "V" => VertexSlots.slots G.H e

include hE

theorem prob_spec (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei i.val) :
    Reads u a z s b (prob E ev ei) (TreeAtoms.prob G v i p) := by
  classical
  have hb := (ArrayGamePoint.counts_le _).trans hE.hb
  have hc := ArrayCounts.counts_spec hE.h hb hE.hr hE.hrows hv
  change Reads u a z s b (prob E ev ei)
    (∑ c ∈ Finset.univ.filter (fun c : MatrixAtoms.Count G v ↦ i.val < c.val.val),
      GameProduct.count p v c)
  rw [Finset.sum_filter]
  refine hc.total (C' := ArrayCounts.counts E.outer.run E.outer.rows ev.outer)
    (fun j _ ↦ ArrayCounts.counts_spec hE.h hb (hE.hr.outer j) (hE.hrows.outer j)
      (hv.outer j)) _ ?_
  intro c
  have hj : Reads u a (Γ := Γ.indexed) (z, (GameSlots.counts G v).key c) s b idx c.val.val :=
    ⟨trivial, rfl⟩
  by_cases h : i.val < c.val.val
  · rw [ite_eq_left h]
    exact ArrayAtom.read_not_le hj (hi.outer _) (not_le.mpr h)
      (Env.count_spec (hE.outer _) (hv.outer _) (i := c) hj)
  · rw [ite_eq_right h]
    exact ArrayAtom.read_le hj (hi.outer _) (le_of_not_gt h) ArrayAtom.zero_read

theorem inc_spec (hv : Reads u a z s b ev ((V).key v)) :
    Reads u a z s b (inc E ev) (TreeAtoms.inc G v p) :=
  minus (Env.sign_spec hE hv (bit := true) (ei := lit 1)
      ⟨(ArrayRaw.one_le _).trans hE.h.raw.budget, rfl⟩)
    (Env.sign_spec hE hv (bit := false) (ei := lit 0) ⟨Nat.zero_le _, rfl⟩)

theorem inventory_spec (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (inventory E ex) (TreeAtoms.inventory G x p) :=
  neg (times (hE.h.z_read hx) (ArrayGamePrice.price_spec hE (ArrayGamePrice.leaf_spec hE hx)))

theorem cost_spec (hb : budget u.k ≤ b) (hr : Reads u a z s b er r.val)
    (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (cost E er ex) (TreeAtoms.cost G r x p) :=
  neg (times (Env.common_spec hE hr hx)
    (ArrayCharge.charge_spec hE.h ((Nat.le_add_left ..).trans hb) hE.hr hr hx))

/-- The second half of an edge row corrects the mean with the complementary discount. -/
def edgePacket (E : Env Γ) (v j : Expr Γ ℕ) : Packet Γ :=
  let d := ArraySupport.discount E.run v
  let l := ArrayCells.len v
  Packet.ifLE m j
    (.affine ((rewardLit 1 - d) * l) (rewardLit 0 - prob E v (j - m)))
    (.tail (d * l) Expr.beta (prob E v j) (inc E v))

/-- Decode the same consecutive ranges as `ArrayAtomSlots.tree`. -/
def packet (E : Env Γ) (y key : Expr Γ ℕ) : Packet Γ :=
  let width : Expr Γ ℕ := m.add m
  let start := (ArraySupport.edges E.run).size.mul width
  let j := key - start
  let k := j - siteCount
  Packet.ifLE start key
    (.ifLE siteCount j
      (.ifLE (E.rows.mul siteCount) k
        (.affine (rewardLit 1) (ArrayGamePrice.slope E y))
        (.affine (rewardLit 1) (cost E (k.head siteCount) (k.tail siteCount))))
      (.affine (rewardLit 1) (inventory E j)))
    (edgePacket E (key.head width) (key.tail width))

variable {y key : Expr Γ ℕ} {x' : ↥G.S}

private theorem edgePacket_spec [∀ d, Nonempty (G.I d)]
    (hb : budget u.k ≤ b) (hmle : G.m ≤ b)
    {w : TreeAtoms.Edge G} {j : Fin G.m ⊕ Fin G.m}
    (hv : Reads u a z s b ev ((V).key w.val))
    (hj : Reads u a z s b ei (((Slots.fin G.m).sum (Slots.fin G.m)).key j)) :
    ArrayAtom.Reads u a z s b (edgePacket E ev ei) (TreeAtoms.c G (.inl (w,j)))
      (TreeAtoms.a G x' (.inl (w,j))) p := by
  have hs : ArraySupport.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have scale := ArraySupport.scales_le hs
  have four := (by decide : 4 ≤ 512).trans (Expr.budget_const scale)
  have hd := ArraySupport.discount_spec hE.h hs hE.hr hv
  have hl := ArrayCells.len_spec hE.h.raw hE.h.hk (ArrayGamePrice.cells_le hE) hv
  have hm : Reads u a z s b m G.m := hE.h.m_read
  unfold edgePacket
  rcases j with i | i
  · change Reads u a z s b ei i.val at hj
    refine ArrayAtom.Reads.ifLE_of_not_le hm hj (not_le.mpr i.isLt) ?_
    exact ArrayAtom.Reads.tail four hE.hp (TreeAtoms.affine_prob G w i)
      (TreeAtoms.affine_inc G w) (times hd hl)
      ⟨Expr.beta_ok scale, Expr.beta_eval⟩ (prob_spec hE hv hj) (inc_spec hE hv)
  · change Reads u a z s b ei (G.m + i.val) at hj
    refine ArrayAtom.Reads.ifLE_of_le hm hj (Nat.le_add_right ..) ?_
    have one : Reads u a z s b (rewardLit 1) 1 := ⟨⟨show 1 ≤ b by omega, trivial⟩, Nat.cast_one⟩
    have hi := dropOffset hj hm hmle
    exact ArrayAtom.Reads.affine four hE.hp (TreeAtoms.affine_prob G w i).neg
      (times (minus one hd) hl) (neg (prob_spec hE hv hi))

/-- All six fields at every occupied tree key, in every mode of the point reader. -/
theorem packet_spec {j : TreeAtoms.Ix G} {x : ↥G.S}
    (hb : budget u.k ≤ b)
    (hy : Reads u a z s b y (e.symm x.val).val)
    (hkey : Reads u a z s b key ((GameSlots.tree G e V).key j)) :
    ArrayAtom.Reads u a z s b (packet E y key) (TreeAtoms.c G j) (TreeAtoms.a G x j) p := by
  let _ : ∀ d, Nonempty (G.I d) :=
    GameProduct.nonempty G.cap G.H.cell (Fin (t+1)) _ (by simpa using hE.h.hcap)
  have hs : ArraySupport.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have four := (by decide : 4 ≤ 512).trans (Expr.budget_const (ArraySupport.scales_le hs))
  have one : Reads u a z s b (rewardLit 1) 1 := ⟨⟨show 1 ≤ b by omega, trivial⟩, Nat.cast_one⟩
  have he := ArraySupport.edges_spec (G := G) hE.h.raw hE.h.hk (ArrayGamePrice.cells_le hE) hE.hr
  have hm : Reads u a z s b m G.m := hE.h.m_read
  have hx : Reads u a z s b siteCount (card X) := hE.h.raw.count
  have h := ArrayCounts.bounds hE.h
  have base := (ArrayGameInput.base_le _).trans hE.h.budget
  have room := (ArrayAtomSlots.tree_spec G e V he hE.hrows hx hm h base).bound
  have bound := ((GameSlots.tree G e V).bounded j).trans_le room
  rw [GameSlots.tree_size] at room
  have pair : G.m + G.m ≤ b := by
    rw [← mul_two]
    apply le_trans _ (h.testStride.trans base)
    exact Nat.mul_le_mul ((le_max_left ..).trans (Nat.le_succ _)) (Nat.le_add_left ..)
  have hmle : G.m ≤ b := by omega
  have hw := ArrayEntries.readAdd hm hm hmle
  have start := ArrayEntries.readMul he.size hw he.bound pair
  have fit : (GameSlots.edge G V).size * (G.m + G.m) ≤ b := (Nat.le_add_right ..).trans room
  have sites : card X ≤ b := by omega
  have rows := ArrayEntries.readMul hE.hrows hx (ArrayEntries.rows_le G e V h base) sites
  unfold packet
  rcases j with ⟨w,i⟩ | (q | (⟨r,q⟩ | ⟨⟩))
  · rw [GameSlots.tree_key_tail] at hkey bound
    have col : ((Slots.fin G.m).sum (Slots.fin G.m)).key i < G.m + G.m :=
      ((Slots.fin G.m).sum (Slots.fin G.m)).bounded i
    have lt := ((GameSlots.edge G V).prod ((Slots.fin G.m).sum (Slots.fin G.m))).bounded (w,i)
    refine ArrayAtom.Reads.ifLE_of_not_le start hkey (not_le.mpr lt) ?_
    obtain ⟨hv, hi⟩ := ArrayEntries.readPair hkey hw bound.le col pair
    exact edgePacket_spec hE hb hmle hv hi
  · rw [GameSlots.tree_key_site] at hkey
    refine ArrayAtom.Reads.ifLE_of_le start hkey (Nat.le_add_right ..) ?_
    have hj := dropOffset hkey start fit
    refine ArrayAtom.Reads.ifLE_of_not_le hx hj (not_le.mpr (e.symm q).isLt) ?_
    exact ArrayAtom.Reads.affine four hE.hp (TreeAtoms.affine_inventory G q) one
      (inventory_spec hE hj)
  · rw [GameSlots.tree_key_row] at hkey bound
    refine ArrayAtom.Reads.ifLE_of_le start hkey (Nat.le_add_right ..) ?_
    have hj := dropOffset hkey start fit
    refine ArrayAtom.Reads.ifLE_of_le hx hj (Nat.le_add_right ..) ?_
    have hk := dropOffset hj hx sites
    have lt := ((Slots.fin (t+1)).prod (Slots.sites e.symm)).bounded (r,q)
    refine ArrayAtom.Reads.ifLE_of_not_le rows hk (not_le.mpr lt) ?_
    obtain ⟨hr, hq⟩ := ArrayEntries.readPair hk hx (by omega) (e.symm q).isLt sites
    exact ArrayAtom.Reads.affine four hE.hp (TreeAtoms.affine_cost G r q) one
      (cost_spec hE hb hr hq)
  · rw [GameSlots.tree_key_service] at hkey
    refine ArrayAtom.Reads.ifLE_of_le start hkey (Nat.le_add_right ..) ?_
    have hj := dropOffset hkey start fit
    refine ArrayAtom.Reads.ifLE_of_le hx hj (Nat.le_add_right ..) ?_
    have hk := dropOffset hj hx sites
    refine ArrayAtom.Reads.ifLE_of_le rows hk (Nat.le_add_right ..) ?_
    exact ArrayAtom.Reads.affine four hE.hp (TreeAtoms.affine_service G x) one
      (ArrayGamePrice.slope_spec hE hy)

end OnlineMetricMatching.PathAllocation.ArrayTreePacket
