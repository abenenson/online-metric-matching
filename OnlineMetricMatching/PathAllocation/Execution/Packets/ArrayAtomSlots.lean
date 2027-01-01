module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCode
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlotsBounds

/-!
# Occupancy tests for the sampled payoff

Each family supplies a physical length via `size` and an occupancy test via
`active`. The `size` field of its specification proves the length safe to read.
Only the matrix family needs a dependent row. Its edge test guards the count
code, and the row length guards the test inside the padded part of the stride.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayAtomSlots

open LocalArrays
open ArraySites (Reads)
open SlotCode (dense)
open Fintype (card)

variable {Γ : Scope}

/-- Two tails per edge, then inventory, row charges and the service constant. -/
def tree (edges : SlotCode Γ) (rows sites m : Expr Γ ℕ) : SlotCode Γ :=
  let tail := dense m
  let site := dense sites
  (edges.prod (tail.sum tail)).sum
    (site.sum (((dense rows).prod site).sum (dense (Expr.lit 1))))

/-- Each possible count carries row, site and group checks. -/
def tests (rows sites : Expr Γ ℕ) : SlotCode Γ :=
  (dense rows).sum ((dense sites).sum (dense (Expr.lit 2)))

/-- Reserve space for every count from zero through the total capacity. -/
def matrixWidth (rows sites m : Expr Γ ℕ) : Expr Γ ℕ :=
  m.succ.mul (tests rows sites).size

/-- Discrepancies and the padded family of count tests. -/
def matrix (edges : SlotCode Γ) (counts : Expr Γ ℕ → SlotCode Γ)
    (rows sites m : Expr Γ ℕ) : SlotCode Γ :=
  (edges.prod ((dense rows).prod (dense sites))).sum
    (edges.sigma (fun v ↦ (counts v).prod (tests rows sites)) (matrixWidth rows sites m))

/-- Steps, offer margins and terminal margins for one edge. -/
def flowRow (verts offers : SlotCode Γ) (sites : Expr Γ ℕ) : SlotCode Γ :=
  (offers.prod (verts.sum (dense sites))).sum (offers.sum verts)

/-- One copy of the flow row per occupied edge. -/
def flow (verts edges offers : SlotCode Γ) (sites : Expr Γ ℕ) : SlotCode Γ :=
  edges.prod (flowRow verts offers sites)

/-- The three tables in payoff evaluation order. -/
def atoms (verts edges offers : SlotCode Γ) (counts : Expr Γ ℕ → SlotCode Γ)
    (rows sites m : Expr Γ ℕ) : SlotCode Γ :=
  (tree edges rows sites m).sum
    ((matrix edges counts rows sites m).sum (flow verts edges offers sites))

variable {t k : ℕ} {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {verts edges offers : SlotCode Γ} {counts : Expr Γ ℕ → SlotCode Γ}
  {rows sites m : Expr Γ ℕ}

/-- The tree table fits even when some physical edge addresses are empty. -/
theorem tree_spec (he : edges.Spec (GameSlots.edge G V) u a z s b)
    (hr : Reads u a z s b rows (t+1)) (hx : Reads u a z s b sites (card X))
    (hm : Reads u a z s b m G.m)
    (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b) :
    (tree edges rows sites m).Spec (GameSlots.tree G e V) u a z s b := by
  have one : 1 ≤ b := h.unit.trans hb
  have room := h.tail.trans hb
  rw [GameSlots.tree_size] at room
  have len := h.tests.trans hb
  rw [GameSlots.tests_size] at len
  -- The stride also pays for the two tails without cancelling an edge count.
  have pair : G.m + G.m ≤ b := by
    rw [← mul_two]
    apply le_trans _ (h.testStride.trans hb)
    exact Nat.mul_le_mul ((le_max_left ..).trans (Nat.le_succ _)) (Nat.le_add_left ..)
  have tail := SlotCode.Spec.fin hm (by omega) one
  have site := SlotCode.Spec.sites e.symm hx (by omega) one
  have row := SlotCode.Spec.fin hr (by omega) one
  have unit : (dense (Expr.lit 1)).Spec GameSlots.singleton u a z s b := by
    refine SlotCode.Spec.dense ⟨one, rfl⟩ one one ?_
    intro j hj
    rw [GameSlots.singleton_size] at hj
    exact ⟨(), (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm⟩
  have cost := row.prod site (show (t+1) * card X ≤ b by omega)
  have tails := he.prod (tail.sum tail pair) (show V.size * (G.m + G.m) ≤ b by omega)
  exact tails.sum (site.sum (cost.sum unit (show (t+1) * card X + 1 ≤ b by omega))
    (show card X + ((t+1) * card X + 1) ≤ b by omega)) room

omit [Nonempty X] [MetricSpace X] in
theorem tests_spec (hr : Reads u a z s b rows (t+1))
    (hx : Reads u a z s b sites (card X)) (room : (GameSlots.tests t e).size ≤ b) :
    (tests rows sites).Spec (GameSlots.tests t e) u a z s b := by
  rw [GameSlots.tests_size] at room
  have two : 2 ≤ b := by omega
  have one : 1 ≤ b := by omega
  have bit : (dense (Expr.lit 2)).Spec GameSlots.bit u a z s b := by
    refine SlotCode.Spec.dense ⟨two, rfl⟩ two one ?_
    intro j hj
    rw [GameSlots.bit_size] at hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have site := SlotCode.Spec.sites e.symm hx (by omega) one
  exact (SlotCode.Spec.fin hr (by omega) one).sum
    (site.sum bit (show card X + 2 ≤ b by omega)) room

/-- The runtime capacity gives exactly the stride of the mathematical layout. -/
theorem matrixWidth_spec (hr : Reads u a z s b rows (t+1))
    (hx : Reads u a z s b sites (card X)) (hm : Reads u a z s b m G.m)
    (hc : ∑ x, G.cap x ≤ G.m) (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b) :
    Reads u a z s b (matrixWidth rows sites m) (GameSlots.matrixWidth G) := by
  have ht := tests_spec e hr hx (h.tests.trans hb)
  have hs : Reads u a z s b m.succ (G.m + 1) := ⟨⟨hm.ok, trivial⟩, congrArg Nat.succ hm.eval⟩
  have room := h.testStride.trans hb
  unfold GameSlots.matrixWidth at room ⊢
  rw [GameSlots.limit_eq G hc, Nat.add_assoc (t+1)] at room ⊢
  have bound := (Nat.le_mul_of_pos_right (G.m+1)
    (show 0 < t+1 + (card X + 2) by omega)).trans room
  exact ⟨⟨hs.ok, ht.size.ok, hs.eval.trans_le bound, ht.size.eval.trans_le ht.bound⟩,
    congrArg₂ Nat.mul hs.eval ht.size.eval⟩

/-- Count code is required only at the key of the vertex underlying a genuine edge. -/
theorem matrix_spec (he : edges.Spec (GameSlots.edge G V) u a z s b)
    (hcounts : ∀ v x, Reads u a z s b x (V.key v) →
      (counts x).Spec (GameSlots.counts G v) u a z s b)
    (hr : Reads u a z s b rows (t+1)) (hx : Reads u a z s b sites (card X))
    (hm : Reads u a z s b m G.m) (hc : ∑ x, G.cap x ≤ G.m)
    (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b) :
    (matrix edges counts rows sites m).Spec (GameSlots.matrix G e V) u a z s b := by
  have one : 1 ≤ b := h.unit.trans hb
  have room := h.penalties.trans hb
  rw [GameSlots.matrix_size] at room
  have len := h.tests.trans hb
  have test := tests_spec e hr hx len
  rw [GameSlots.tests_size] at len
  have tail := h.tail.trans hb
  rw [GameSlots.tree_size] at tail
  have row := SlotCode.Spec.fin hr (by omega) one
  have site := SlotCode.Spec.sites e.symm hx (by omega) one
  have gap := he.prod (row.prod site (show (t+1) * card X ≤ b by omega))
    (show V.size * ((t+1) * card X) ≤ b by omega)
  have fit (v : MatrixAtoms.Edge G) :
      ((GameSlots.counts G v.val).prod (GameSlots.tests t e)).size ≤ GameSlots.matrixWidth G :=
    Nat.mul_le_mul (GameSlots.counts_le_limit G v.val) (by rw [GameSlots.tests_size]; omega)
  refine gap.sum (he.sigma (T := fun v ↦ (GameSlots.counts G v.val).prod (GameSlots.tests t e))
    (F := fun x ↦ (counts x).prod (tests rows sites)) fit
    (matrixWidth_spec G e V hr hx hm hc h hb) (h.testStride.trans hb)
    (show V.size * GameSlots.matrixWidth G ≤ b by omega) ?_) room
  intro v x hv
  exact (hcounts v.val x hv).prod test ((fit v).trans (h.testStride.trans hb))

theorem flowRow_spec (hv : verts.Spec V u a z s b)
    (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (hx : Reads u a z s b sites (card X))
    (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b) :
    (flowRow verts offers sites).Spec (GameSlots.flowRow G e V) u a z s b := by
  have room := h.routeRow.trans hb
  rw [GameSlots.flowRow_size] at room
  have pos : 0 < (GameSlots.offer t k).size := by
    rw [GameSlots.offer_size]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have step : (GameSlots.offer t k).size * (V.size + card X) ≤ b :=
    (Nat.le_add_right ..).trans room
  have width := (Nat.le_mul_of_pos_left _ pos).trans step
  have site := SlotCode.Spec.sites e.symm hx ((Nat.le_add_left ..).trans width) (h.unit.trans hb)
  exact (ho.prod (hv.sum site width) step).sum (ho.sum hv ((Nat.le_add_left ..).trans room)) room

theorem flow_spec (hv : verts.Spec V u a z s b) (he : edges.Spec (GameSlots.edge G V) u a z s b)
    (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (hx : Reads u a z s b sites (card X))
    (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b) :
    (flow verts edges offers sites).Spec (GameSlots.flow G e V) u a z s b := by
  exact he.prod (flowRow_spec G e V hv ho hx h hb) (h.routes.trans hb)

/-- All three occupied images and their total physical length under one budget. -/
theorem atoms_spec (hver : verts.Spec V u a z s b) (he : edges.Spec (GameSlots.edge G V) u a z s b)
    (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (hcounts : ∀ v x, Reads u a z s b x (V.key v) →
      (counts x).Spec (GameSlots.counts G v) u a z s b)
    (hr : Reads u a z s b rows (t+1)) (hsite : Reads u a z s b sites (card X))
    (hmem : Reads u a z s b m G.m)
    (hk : 1 ≤ k) (hx : card X ≤ k) (hv : V.size ≤ (k+1)^5)
    (ht : t+1 ≤ ∑ x, G.cap x) (hc : ∑ x, G.cap x ≤ G.m) (hm : G.m ≤ k^10)
    (hb : GameExpansion.P k ≤ b) :
    (atoms verts edges offers counts rows sites m).Spec (GameSlots.atoms G e V) u a z s b := by
  have h := GameSlots.bounds G e V hk hx hv ht hc hm
  have tail := tree_spec G e V he hr hsite hmem h hb
  have penalties := matrix_spec G e V he hcounts hr hsite hmem hc h hb
  have routes := flow_spec G e V hver he ho hsite h hb
  have room := h.expansion.trans hb
  rw [GameSlots.atoms_size] at room
  exact tail.sum (penalties.sum routes ((Nat.le_add_left ..).trans room)) room

end OnlineMetricMatching.PathAllocation.ArrayAtomSlots
