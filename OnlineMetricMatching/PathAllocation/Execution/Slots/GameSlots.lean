module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayScanSumsSlots
public import OnlineMetricMatching.PathAllocation.Solver.GameExpansion

/-!
# Addresses for the sampled product and its payoff

`blocks`, `fiber` and `entries` use one padded row per block. The count column
is the remaining capacity itself, including gaps for impossible values.
`atoms` concatenates the tree, matrix and flow tables in evaluation order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.GameSlots

open LocalArrays (Slots)
open SampleTree (top)
open Fintype (card)

/-- A crossing or constant term occupies one cell. -/
def singleton : Slots Unit :=
  ⟨1, fun _ ↦ 0, fun _ ↦ Nat.zero_lt_one, fun _ _ _ ↦ Subsingleton.elim ..⟩

/-- Sign and group bits, in false-then-true order. -/
def bit : Slots Bool :=
  ⟨2, Bool.toNat, by decide, by intro a b; cases a <;> cases b <;> decide⟩

/-- Exponents already have consecutive natural labels. -/
def bin (k : ℕ) : Slots (SampleMenu.B k) :=
  ⟨top k + 1, Subtype.val, fun i ↦ Finset.mem_range.mp i.property, Subtype.val_injective⟩

/-- One row consists of a crossing and all bin, level and optional scale triples. -/
def offer (t k : ℕ) : Slots (SampleMenu.O (Fin (t+1)) (topLevel k) k) :=
  (Slots.fin (t+1)).prod (singleton.sum
    ((bin k).prod ((Slots.fin (topLevel k + 1)).prod (bin k).option)))

variable {t k : ℕ}

@[simp] theorem singleton_size : singleton.size = 1 := rfl

@[simp] theorem singleton_key : singleton.key () = 0 := rfl

@[simp] theorem bit_size : bit.size = 2 := rfl

@[simp] theorem bit_key (b : Bool) : bit.key b = b.toNat := rfl

@[simp] theorem bin_size (k : ℕ) : (bin k).size = top k + 1 := rfl

@[simp] theorem bin_key (i : SampleMenu.B k) : (bin k).key i = i.val := rfl

@[simp] theorem offer_size (t k : ℕ) :
    (offer t k).size = (t+1) * (1 + (top k + 1) * ((topLevel k + 1) * (top k + 2))) := rfl

@[simp] theorem offer_key_cross (r : Fin (t+1)) :
    (offer t k).key (r, .inl ()) =
      r.val * (1 + (top k + 1) * ((topLevel k + 1) * (top k + 2))) + 0 := rfl

@[simp] theorem offer_key_bin (r : Fin (t+1)) (a : SampleMenu.B k)
    (i : Fin (topLevel k + 1)) (h : Option (SampleMenu.B k)) :
    (offer t k).key (r, .inr (a, i, h)) =
      r.val * (1 + (top k + 1) * ((topLevel k + 1) * (top k + 2))) +
        (1 + (a.val * ((topLevel k + 1) * (top k + 2)) +
          (i.val * (top k + 2) + (bin k).option.key h))) := rfl

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)

local notation "Row" => Fin (t+1)
local notation "Offer" => SampleMenu.O Row (topLevel k) k

/-- The domain of the sampled coordinate family. -/
abbrev Block := GameProduct.Block Row G.H.Vertex Offer

/-- Pull the five consecutive address ranges back along the constructor equivalence. -/
def blocks : Slots (Block G) :=
  let rows := Slots.fin (t+1)
  let s := V.sum (rows.sum (V.sum ((V.prod rows).sum (V.prod (offer t k)))))
  ⟨s.size, fun b ↦ s.key (GameProduct.blockEquiv b), fun b ↦ s.bounded (GameProduct.blockEquiv b),
    s.injective.comp GameProduct.blockEquiv.injective⟩

@[simp] theorem blocks_size :
    (blocks G V).size = V.size + ((t+1) + (V.size +
      (V.size * (t+1) + V.size * (offer t k).size))) := rfl

@[simp] theorem blocks_key_price (v : G.H.Vertex) :
    (blocks G V).key (.price v) = V.key v := rfl

@[simp] theorem blocks_key_common (r : Row) :
    (blocks G V).key (.common r) = V.size + r.val := rfl

@[simp] theorem blocks_key_count (v : G.H.Vertex) :
    (blocks G V).key (.count v) = V.size + ((t+1) + V.key v) := rfl

@[simp] theorem blocks_key_branch (v : G.H.Vertex) (r : Row) :
    (blocks G V).key (.branch v r) =
      V.size + ((t+1) + (V.size + (V.key v * (t+1) + r.val))) := rfl

@[simp] theorem blocks_key_route (v : G.H.Vertex) (o : Offer) :
    (blocks G V).key (.route v o) = V.size + ((t+1) + (V.size +
      (V.size * (t+1) + (V.key v * (offer t k).size + (offer t k).key o)))) := rfl

/-- Removing the root preserves all vertex keys. -/
def edge : Slots (MatrixAtoms.Edge G) :=
  V.restrict fun v ↦ v ∈ (SampleLift.base G.D G.ω G.m).edges

@[simp] theorem edge_key (v : MatrixAtoms.Edge G) : (edge G V).key v = V.key v.val := rfl

@[simp] theorem edge_size : (edge G V).size = V.size := rfl

/-- Keep precisely the possible counts, without compacting their addresses. -/
def counts (v : G.H.Vertex) : Slots (MatrixAtoms.Count G v) :=
  (Slots.fin _).restrict (PossibleCount G.cap (G.H.cell v) (card Row))

@[simp] theorem counts_key (v : G.H.Vertex) (i : MatrixAtoms.Count G v) :
    (counts G v).key i = i.val.val := rfl

@[simp] theorem counts_size (v : G.H.Vertex) :
    (counts G v).size = cellCap G.cap (G.H.cell v) + 1 := rfl

/-- In range, the possible-count test recognizes exactly the occupied columns. -/
theorem counts_hit (v : G.H.Vertex) (i : Fin (cellCap G.cap (G.H.cell v) + 1)) :
    (∃ j, (counts G v).key j = i.val) ↔ PossibleCount G.cap (G.H.cell v) (t+1) i := by
  have hrow : card Row = t+1 := Fintype.card_fin _
  constructor
  · rintro ⟨j, hj⟩
    have he : j.val = i := Fin.ext hj
    simpa only [he, hrow] using j.property
  · exact fun h ↦ ⟨⟨i, by rwa [hrow]⟩, rfl⟩

/-- Each cell is a subset of the full capacity. -/
theorem counts_le (hc : ∑ x, G.cap x ≤ G.m) (v : G.H.Vertex) :
    (counts G v).size ≤ G.m + 1 :=
  Nat.succ_le_succ ((cellCap_le _ _).trans hc)

/-- Column layout in each of the five kinds of row. -/
def fiber : (b : Block G) → Slots (G.I b)
  | .price _ => bit
  | .common _ => Slots.sites e.symm
  | .count v => counts G v
  | .branch v _ => (counts G v).prod (Slots.sites e.symm)
  | .route _ _ => (V.prod V).option

@[simp] theorem price_size (v : G.H.Vertex) : (fiber G e V (.price v)).size = 2 := rfl

@[simp] theorem common_size (r : Row) : (fiber G e V (.common r)).size = card X := rfl

@[simp] theorem count_size (v : G.H.Vertex) :
    (fiber G e V (.count v)).size = (counts G v).size := rfl

@[simp] theorem branch_size (v : G.H.Vertex) (r : Row) :
    (fiber G e V (.branch v r)).size = (counts G v).size * card X := rfl

@[simp] theorem route_size (v : G.H.Vertex) (o : Offer) :
    (fiber G e V (.route v o)).size = V.size * V.size + 1 := rfl

@[simp] theorem price_key (v : G.H.Vertex) (d : Bool) :
    (fiber G e V (.price v)).key d = d.toNat := rfl

@[simp] theorem common_key (r : Row) (x : X) :
    (fiber G e V (.common r)).key x = (e.symm x).val := rfl

@[simp] theorem count_key (v : G.H.Vertex) (i : MatrixAtoms.Count G v) :
    (fiber G e V (.count v)).key i = i.val.val := rfl

@[simp] theorem branch_key (v : G.H.Vertex) (r : Row) (i : MatrixAtoms.Count G v) (x : X) :
    (fiber G e V (.branch v r)).key (i, x) = i.val.val * card X + (e.symm x).val := rfl

@[simp] theorem route_key_none (v : G.H.Vertex) (o : Offer) :
    (fiber G e V (.route v o)).key none = 0 := rfl

@[simp] theorem route_key_some (v : G.H.Vertex) (o : Offer) (w z : G.H.Vertex) :
    (fiber G e V (.route v o)).key (some (w, z)) = V.key w * V.size + V.key z + 1 := rfl

/-- The maximum keeps the layout total even for data exceeding the intended capacity. -/
def limit := max G.m (∑ x, G.cap x)

theorem limit_eq (hc : ∑ x, G.cap x ≤ G.m) : limit G = G.m := max_eq_left hc

/-- Shared stride for all product blocks. -/
def entryWidth := (limit G + 1) * (card X + 1) + (V.size + 1)^2 + 2

theorem counts_le_limit (v : G.H.Vertex) : (counts G v).size ≤ limit G + 1 :=
  Nat.succ_le_succ ((cellCap_le _ _).trans (le_max_right ..))

/-- The stride accommodates even a full count-by-site or route-pair row. -/
theorem fiber_le (b : Block G) : (fiber G e V b).size ≤ entryWidth G V := by
  have h := counts_le_limit G
  unfold entryWidth
  cases b with
  | price v => rw [price_size]; omega
  | common r =>
    rw [common_size, Nat.succ_mul]
    omega
  | count v =>
    rw [count_size, Nat.mul_succ]
    exact (h v).trans (by omega)
  | branch v r =>
    rw [branch_size]
    exact (Nat.mul_le_mul (h v) (Nat.le_succ _)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  | route v o =>
    rw [route_size, sq, Nat.succ_mul V.size, Nat.mul_succ V.size]
    omega

/-- A rectangular allocation with the same column numbers as the individual blocks. -/
def entries : Slots (Σ b, G.I b) :=
  (blocks G V).sigma (fiber G e V) (entryWidth G V) (fiber_le G e V)

@[simp] theorem entries_size : (entries G e V).size = (blocks G V).size * entryWidth G V := rfl

@[simp] theorem entries_key (b : Block G) (i : G.I b) :
    (entries G e V).key ⟨b, i⟩ =
      (blocks G V).key b * entryWidth G V + (fiber G e V b).key i := rfl

/-- Tails, inventory, row charges and the service constant. -/
def tree : Slots (TreeAtoms.Ix G) :=
  let m := Slots.fin G.m
  let s := Slots.sites e.symm
  ((edge G V).prod (m.sum m)).sum (s.sum (((Slots.fin (t+1)).prod s).sum singleton))

@[simp] theorem tree_size :
    (tree G e V).size =
      V.size * (G.m + G.m) + (card X + ((t+1) * card X + 1)) := rfl

@[simp] theorem tree_key_tail (v : TreeAtoms.Edge G) (j : Fin G.m ⊕ Fin G.m) :
    (tree G e V).key (.inl (v, j)) =
      V.key v.val * (G.m + G.m) + ((Slots.fin G.m).sum (Slots.fin G.m)).key j := rfl

@[simp] theorem tree_key_site (x : X) :
    (tree G e V).key (.inr (.inl x)) = V.size * (G.m + G.m) + (e.symm x).val := rfl

@[simp] theorem tree_key_row (r : Row) (x : X) :
    (tree G e V).key (.inr (.inr (.inl (r, x)))) =
      V.size * (G.m + G.m) + (card X + (r.val * card X + (e.symm x).val)) := rfl

@[simp] theorem tree_key_service :
    (tree G e V).key (.inr (.inr (.inr ()))) =
      V.size * (G.m + G.m) + (card X + ((t+1) * card X + 0)) := rfl

section
omit [Nonempty X] [MetricSpace X]

/-- Row, site and group tests for a single count. -/
def tests (t : ℕ) (e : Fin (card X) ≃ X) : Slots (Fin (t+1) ⊕ X ⊕ Bool) :=
  (Slots.fin (t+1)).sum ((Slots.sites e.symm).sum bit)

@[simp] theorem tests_size : (tests t e).size = (t+1) + (card X + 2) := rfl

@[simp] theorem tests_key_row (r : Row) : (tests t e).key (.inl r) = r.val := rfl

@[simp] theorem tests_key_site (x : X) :
    (tests t e).key (.inr (.inl x)) = (t+1) + (e.symm x).val := rfl

@[simp] theorem tests_key_group (d : Bool) :
    (tests t e).key (.inr (.inr d)) = (t+1) + (card X + d.toNat) := rfl

end

/-- Stride per edge in the second matrix table. -/
def matrixWidth := (limit G + 1) * (t+1 + card X + 2)

/-- Discrepancies followed by the padded count tests. -/
def matrix : Slots (MatrixAtoms.Ix G) :=
  let E := edge G V
  (E.prod ((Slots.fin (t+1)).prod (Slots.sites e.symm))).sum
    (E.sigma (fun v ↦ (counts G v.val).prod (tests t e)) (matrixWidth G)
      (fun v ↦ Nat.mul_le_mul (counts_le_limit G v.val) (by rw [tests_size]; omega)))

@[simp] theorem matrix_size :
    (matrix G e V).size = V.size * ((t+1) * card X) + V.size * matrixWidth G := rfl

@[simp] theorem matrix_key_gap (v : MatrixAtoms.Edge G) (r : Row) (x : X) :
    (matrix G e V).key (.inl (v, r, x)) =
      V.key v.val * ((t+1) * card X) + (r.val * card X + (e.symm x).val) := rfl

@[simp] theorem matrix_key_test (v : MatrixAtoms.Edge G) (i : MatrixAtoms.Count G v.val)
    (j : Row ⊕ X ⊕ Bool) :
    (matrix G e V).key (.inr ⟨v, i, j⟩) = V.size * ((t+1) * card X) +
      (V.key v.val * matrixWidth G + (i.val.val * (tests t e).size + (tests t e).key j)) := rfl

/-- Each edge stores the offer-by-step table and then both margins. -/
def flowRow : Slots (FlowAtoms.Slot G) :=
  let O := offer t k
  (O.prod (V.sum (Slots.sites e.symm))).sum (O.sum V)

@[simp] theorem flowRow_size :
    (flowRow G e V).size = (offer t k).size * (V.size + card X) +
      ((offer t k).size + V.size) := rfl

@[simp] theorem flowRow_key_step (o : Offer) (j : G.H.Vertex ⊕ X) :
    (flowRow G e V).key (.inl (o, j)) =
      (offer t k).key o * (V.size + card X) + (V.sum (Slots.sites e.symm)).key j := rfl

@[simp] theorem flowRow_key_offer (o : Offer) :
    (flowRow G e V).key (.inr (.inl o)) =
      (offer t k).size * (V.size + card X) + (offer t k).key o := rfl

@[simp] theorem flowRow_key_terminal (w : G.H.Vertex) :
    (flowRow G e V).key (.inr (.inr w)) =
      (offer t k).size * (V.size + card X) + ((offer t k).size + V.key w) := rfl

/-- Edge-major layout of the flow table. -/
def flow : Slots (FlowAtoms.Ix G) := (edge G V).prod (flowRow G e V)

@[simp] theorem flow_size : (flow G e V).size = V.size * (flowRow G e V).size := rfl

@[simp] theorem flow_key (v : FlowAtoms.Edge G) (j : FlowAtoms.Slot G) :
    (flow G e V).key (v, j) = V.key v.val * (flowRow G e V).size + (flowRow G e V).key j := rfl

/-- All three families in the same order as the payoff expansion. -/
def atoms : Slots (GameExpansion.Ix G) :=
  (tree G e V).sum ((matrix G e V).sum (flow G e V))

@[simp] theorem atoms_size :
    (atoms G e V).size = (tree G e V).size + ((matrix G e V).size + (flow G e V).size) := rfl

@[simp] theorem atoms_key_tree (i : TreeAtoms.Ix G) :
    (atoms G e V).key (.inl i) = (tree G e V).key i := rfl

@[simp] theorem atoms_key_matrix (i : MatrixAtoms.Ix G) :
    (atoms G e V).key (.inr (.inl i)) = (tree G e V).size + (matrix G e V).key i := rfl

@[simp] theorem atoms_key_flow (i : FlowAtoms.Ix G) :
    (atoms G e V).key (.inr (.inr i)) =
      (tree G e V).size + ((matrix G e V).size + (flow G e V).key i) := rfl

end OnlineMetricMatching.PathAllocation.GameSlots
