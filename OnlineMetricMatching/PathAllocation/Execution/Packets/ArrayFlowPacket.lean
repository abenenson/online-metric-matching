module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayFlowMass
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePrice
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayMatrixPacket
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupport
import OnlineMetricMatching.PathAllocation.Solver.GameProductSize

/-!
# Weighted route atoms at occupied flow addresses

Each edge stores one table of offers by steps followed by both kinds of capacity
margin. `packet_spec` reads all six fields, including the price difference per unit
length even for a step carrying no mass.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFlowPacket

open LocalArrays
open ArraySites (Reads siteCount)
open ArrayGamePoint (Env)
open ArrayAtom (Packet)
open Fintype (card)
open scoped Classical

variable {Γ : Scope}

/-- Room for the routed mass, the discount and the physical table. -/
def budget (k : ℕ) := ArrayFlowMass.budget k + ArraySupport.budget k + (k+1)^100

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArrayFlowMass.budget_poly ArraySupport.budget_poly) ArrayMatrixPacket.budget_poly

/-- The price drop is oriented from the source to the destination. -/
def quote (E : Env Γ) (v i : Expr Γ ℕ) : Expr Γ ℝ :=
  (ArrayGamePrice.price E (ArrayRouteSteps.src E.run v i) -
    ArrayGamePrice.price E (ArrayRouteSteps.dst E.run v i)) / ArrayRouteSteps.len E.run v i

/-- Keep the paid length in the multiplier and the menu weight in the offer field. -/
def reward (E : Env Γ) (v o i : Expr Γ ℕ) : Packet Γ :=
  .offer (ArraySupport.factor E.run v * ArrayRouteSteps.step E.run v i) Expr.delta
    (ArrayOfferEdge.weight E.run v o) (ArrayFlowMass.pathMass E v o i) (quote E v i)

/-- Each offer has one column per vertex and one per site. -/
def width (E : Env Γ) := (ArraySupport.verts E.run).size.add siteCount

/-- Split at the first margin and leave the offer or terminal offset intact. -/
def row (E : Env Γ) (v col : Expr Γ ℕ) : Packet Γ :=
  let cut := (ArrayOfferIndex.code E.rows).size.mul (width E)
  .ifLE cut col (.negPos ArrayControls.B₂.cast (ArrayFlowMass.margin E v (col.sub cut)))
    (reward E v (col.head (width E)) (col.tail (width E)))

/-- Decode the edge first, using the full row length including both margins. -/
def packet (E : Env Γ) (key : Expr Γ ℕ) : Packet Γ :=
  let stride := (ArrayAtomSlots.flowRow (ArraySupport.verts E.run)
    (ArrayOfferIndex.code E.rows) siteCount).size
  row E (key.head stride) (key.tail stride)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  (hb : budget u.k ≤ b) {ev eo ei : Expr Γ ℕ}

local notation "V" => VertexSlots.slots G.H e
local notation "O" => GameSlots.offer t u.k
local notation "I" => Slots.sum V (Slots.sites e.symm)

include hb in
private theorem mass_le : ArrayFlowMass.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb)

include hb in
private theorem steps_le : ArrayRouteSteps.budget u.k ≤ b :=
  (Nat.le_add_left ..).trans (mass_le hb)

include hE

private theorem four : 4 ≤ b :=
  (by decide : 4 ≤ 400).trans (hE.h.controls (v := z)).literal_le

private theorem penalty : Reads u a z s b ArrayControls.B₂.cast G.B₂ := by
  refine ⟨⟨(hE.h.controls (v := z)).B₂_ok, trivial⟩, ?_⟩
  change ((ArrayControls.base u.k ^ 30 : ℕ) : ℝ) = G.B₂
  rw [hE.h.B₂, ArrayControls.base, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_mul]

include hb

/-- Length is positive for both tree steps and direct extensions, independently of use. -/
theorem quote_spec {v : G.H.Vertex} {i : G.H.Vertex ⊕ X}
    (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei ((I).key i)) :
    Reads u a z s b (quote E ev ei) (FlowAtoms.price G v i p) := by
  have hs := ArrayGamePrice.price_spec hE
    (ArrayRouteSteps.src_spec hE.h (steps_le hb) hE.hr hv hi)
  have hd := ArrayGamePrice.price_spec hE
    (ArrayRouteSteps.dst_spec hE.h (steps_le hb) hE.hr hv hi)
  have hl := ArrayRouteSteps.len_spec hE.h (steps_le hb) hE.hr hv hi
  have pos : 0 < ((FlowAtoms.fixed G).routes v).len i := by
    cases i with
    | inl w => exact G.H.len_pos w
    | inr x => exact G.H.len_pos (G.H.terminal (SampleTree.depth u.k) v x)
  exact ⟨⟨⟨hs.ok, hd.ok, by intro h; cases h⟩, hl.ok, fun _ ↦ hl.eval.symm ▸ pos.ne'⟩,
    congrArg₂ (· / ·) (congrArg₂ (· - ·) hs.eval hd.eval) hl.eval⟩

private theorem reward_spec [∀ j, Nonempty (G.I j)] {v : FlowAtoms.Edge G}
    {o : ArrayOfferIndex.Offer t u.k} {i : G.H.Vertex ⊕ X}
    (hv : Reads u a z s b ev ((V).key v.val)) (ho : Reads u a z s b eo ((O).key o))
    (hi : Reads u a z s b ei ((I).key i)) :
    ArrayAtom.Reads u a z s b (reward E ev eo ei) (FlowAtoms.c G (v, .inl (o, i)))
      (FlowAtoms.a G (v, .inl (o, i))) p := by
  have support : ArraySupport.budget u.k ≤ b :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb)
  have edge : ArrayOfferEdge.budget u.k ≤ b := (Nat.le_add_right ..).trans (mass_le hb)
  exact ArrayAtom.Reads.offer (four hE) hE.hp (FlowAtoms.pathMass_affine G v.val o i)
    (FlowAtoms.price_affine G v.val i)
    (ArrayMatrixPacket.mulRead (ArraySupport.factor_spec hE.h support hE.hr hv)
      (ArrayRouteSteps.step_spec hE.h (steps_le hb) hE.hr hv hi))
    ⟨Expr.delta_ok (ArraySupport.scales_le support), Expr.delta_eval⟩
    (ArrayOfferEdge.weight_spec hE.h edge hE.hr hv ho)
    (ArrayFlowMass.pathMass_spec hE (mass_le hb) hv ho hi) (quote_spec hE hb hv hi)

/-- The exact coefficient and canonical atom fields at every typed flow address. -/
theorem packet_spec {j : FlowAtoms.Ix G} {key : Expr Γ ℕ}
    (hkey : Reads u a z s b key ((GameSlots.flow G e V).key j)) :
    ArrayAtom.Reads u a z s b (packet E key) (FlowAtoms.c G j) (FlowAtoms.a G j) p := by
  let _ : ∀ j, Nonempty (G.I j) :=
    GameProduct.nonempty G.cap G.H.cell (Fin (t+1)) _ (by simpa using hE.h.hcap)
  have base : GameExpansion.P u.k ≤ b := (Nat.le_add_left ..).trans hb
  have bounds := ArrayCounts.bounds hE.h
  have verts := E.verts_spec hE.h hE.hb hE.hr
  have offers := E.offers_spec hE.h hE.hb hE.hrows
  have stride := ArrayAtomSlots.flowRow_spec G e V verts offers hE.h.raw.count bounds base
  have room := ((GameSlots.flow G e V).bounded j).le.trans (bounds.routes.trans base)
  obtain ⟨v, j⟩ := j
  rw [GameSlots.flow_key] at hkey room
  obtain ⟨hv, hc⟩ := ArrayEntries.readPair hkey stride.size room
    ((GameSlots.flowRow G e V).bounded j) stride.bound
  have len := stride.bound
  rw [GameSlots.flowRow_size] at len
  have table : (O).size * ((V).size + card X) ≤ b := (Nat.le_add_right ..).trans len
  have pos : 0 < (O).size := by
    rw [GameSlots.offer_size]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have fit := (Nat.le_mul_of_pos_left _ pos).trans table
  have hw : Reads u a z s b (width E) ((V).size + card X) :=
    ArrayEntries.readAdd verts.size hE.h.raw.count ((Nat.le_add_left ..).trans fit)
  have cut := ArrayEntries.readMul offers.size hw offers.bound fit
  unfold packet row
  rcases j with ⟨o, i⟩ | m
  · rw [GameSlots.flowRow_key_step] at hc
    have col := (I).bounded i
    have lt := Slots.row_lt ((O).bounded o) col
    obtain ⟨ho, hi⟩ := ArrayEntries.readPair hc hw (lt.le.trans table) col fit
    exact ArrayAtom.Reads.ifLE_of_not_le cut hc lt.not_ge
      (reward_spec hE hb (v := v) (o := o) (i := i) hv ho hi)
  · change Reads u a z s b _ ((O).size * ((V).size + card X) + ((O).sum V).key m) at hc
    have hm := ArrayMatrixPacket.offsetRead cut hc table
    exact ArrayAtom.Reads.ifLE_of_le cut hc (Nat.le_add_right ..)
      (ArrayAtom.Reads.negPos (four hE) hE.hp (FlowAtoms.margin_affine G v m) (penalty hE)
        (ArrayFlowMass.margin_spec hE (mass_le hb) (edge := v) (j := m) hv hm))

end OnlineMetricMatching.PathAllocation.ArrayFlowPacket
