module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayFlowPacket
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayGradient
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayTreePacket

/-!
# Reading one atom of the sampled game

`packet` follows the two nested sums of `GameSlots.atoms`. Each split uses the
physical width of its left table, including all padding. `packet_spec` verifies
the six fields at every occupied key for use in the gradient sum.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPacket

open LocalArrays
open ArraySites (siteCount)
open ArrayGameInput (m)

/-- Read the tree, matrix or flow packet at a global atom address. -/
def packet : ArrayGradient.PacketFn := fun {_} E y key ↦
  let edges := ArraySupport.edges E.run
  let tree := (ArrayAtomSlots.tree edges E.rows siteCount m).size
  let counts := ArrayCounts.counts E.run E.rows
  let matrix := (ArrayAtomSlots.matrix edges counts E.rows siteCount m).size
  let j := key.sub tree
  ArrayAtom.Packet.ifLE tree key
    (.ifLE matrix j (ArrayFlowPacket.packet E (j.sub matrix)) (ArrayMatrixPacket.packet E j))
    (ArrayTreePacket.packet E y key)

/-- The flow budget includes room for the matrix tests. -/
def budget (k : ℕ) := ArrayTreePacket.budget k + ArrayFlowPacket.budget k

/-- The two table boundaries and all three readers fit a polynomial budget. -/
theorem budget_poly : RunningTime.RAM.Poly budget := by
  exact ArrayTreePacket.budget_poly.add ArrayFlowPacket.budget_poly

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e

/-- Every legal reply and occupied key give the atom of the full payoff expansion. -/
theorem packet_spec (hb : budget u.k ≤ b) :
    ArrayGradient.PacketSpec packet u a s b e run G := by
  intro Γ z E p y key x q hE hy hkey
  have ht : ArrayTreePacket.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have hf : ArrayFlowPacket.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  have hm : ArrayMatrixPacket.budget u.k ≤ b := (Nat.le_add_left ..).trans hf
  have h := hE.h
  have counts := (ArrayGamePoint.counts_le _).trans hE.hb
  have edges := ArraySupport.edges_spec (G := G) h.raw h.hk
    ((ArrayCounts.cells_le _).trans counts) hE.hr
  have bounds := ArrayCounts.bounds h
  have tree := ArrayAtomSlots.tree_spec G e V edges hE.hrows h.raw.count h.m_read bounds hm
  unfold packet
  rcases q with i | j
  · rw [GameSlots.atoms_key_tree] at hkey
    exact ArrayAtom.Reads.ifLE_of_not_le tree.size hkey ((GameSlots.tree G e V).bounded i).not_ge
      (ArrayTreePacket.packet_spec hE (j := i) (x := x) ht hy hkey)
  · rw [GameSlots.atoms, Slots.sum_key_inr] at hkey
    refine ArrayAtom.Reads.ifLE_of_le tree.size hkey (Nat.le_add_right ..) ?_
    have hj := ArrayMatrixPacket.offsetRead tree.size hkey tree.bound
    have matrix := ArrayAtomSlots.matrix_spec G e V
      (counts := ArrayCounts.counts E.run E.rows) edges
      (fun v _ ↦ ArrayCounts.counts_spec h counts (v := v) hE.hr hE.hrows)
      hE.hrows h.raw.count h.m_read h.total.le bounds hm
    rcases j with i | i
    · rw [Slots.sum_key_inl] at hj
      exact ArrayAtom.Reads.ifLE_of_not_le matrix.size hj
        ((GameSlots.matrix G e V).bounded i).not_ge
        (ArrayMatrixPacket.packet_spec hE hm (j := i) hj)
    · rw [Slots.sum_key_inr] at hj
      exact ArrayAtom.Reads.ifLE_of_le matrix.size hj (Nat.le_add_right ..)
        (ArrayFlowPacket.packet_spec hE hf (j := i)
          (ArrayMatrixPacket.offsetRead matrix.size hj matrix.bound))

end OnlineMetricMatching.PathAllocation.ArrayPacket
