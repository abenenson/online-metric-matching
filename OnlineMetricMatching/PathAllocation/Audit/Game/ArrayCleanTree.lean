module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanAtomPacket
public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanMenuCharge
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPointPrice
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanSupport
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayTreePacket

/-!
# Code certificates for tree atoms

`tree_packet` certifies all six fields at any clean key. The two halves of
an edge row share the count scan in `tree_prob`. The other rows use the
price, charge and reply expressions in the original scope.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayGamePoint (Env)
open ArrayAtom (Packet)

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {E : Env Γ} (hE : Env.Clean s E)
  {v i j x r y key : Expr Γ ℕ}

include hE

/-- Lift the threshold and point under the index of the count scan. -/
theorem tree_prob (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayTreePacket.prob E v i) :=
  (counts_counts hE.run hE.rows hv).total
    (counts_counts hE.outer.run hE.outer.rows hv.outer)
    (idx.ifLE hi.outer (reward_lit 0) (hE.outer.count hv.outer idx))

/-- The normalized increment uses both sign coordinates. -/
theorem tree_inc (hv : Clean s v) : Clean s (ArrayTreePacket.inc E v) :=
  (hE.sign hv (lit 1)).subR (hE.sign hv (lit 0))

/-- Certify the inventory and price reads at the same site. -/
theorem tree_inventory (hx : Clean s x) : Clean s (ArrayTreePacket.inventory E x) :=
  (reward_lit 0).subR (hx.gameInput_z.mulR (hE.price (hE.leaf hx)))

/-- The common coordinate and the charge use the same row and site. -/
theorem tree_cost (hr : Clean s r) (hx : Clean s x) :
    Clean s (ArrayTreePacket.cost E r x) :=
  (reward_lit 0).subR ((hE.common hr hx).mulR (charge_charge hE.run hr hx))

/-- Certify both the complementary discount and the tail reward. -/
theorem tree_edgePacket (hv : Clean s v) (hj : Clean s j) :
    Packet.Clean s (ArrayTreePacket.edgePacket E v j) := by
  have hd := support_discount hE.run hv
  have hl := cells_len hv
  exact .ifLE gameInput_m hj
    (.affine (((reward_lit 1).subR hd).mulR hl)
      ((reward_lit 0).subR (tree_prob hE hv (hj.sub gameInput_m))))
    (.tail (hd.mulR hl) budget_beta (tree_prob hE hv hj) (tree_inc hE hv))

/-- All tree packet fields are clean, independently of which range contains the key. -/
theorem tree_packet (hy : Clean s y) (hk : Clean s key) :
    Packet.Clean s (ArrayTreePacket.packet E y key) := by
  have hw := (gameInput_m (Γ := Γ) (s := s)).add gameInput_m
  have hs := hE.run.support_edges.size.mul hw
  have hj := hk.sub hs
  have ht := hj.sub siteCount
  exact .ifLE hs hk
    (.ifLE siteCount hj
      (.ifLE (hE.rows.mul siteCount) ht
        (.affine (reward_lit 1) (hE.slope hy))
        (.affine (reward_lit 1) (tree_cost hE (ht.head siteCount) (ht.tail siteCount))))
      (.affine (reward_lit 1) (tree_inventory hE hj)))
    (tree_edgePacket hE (hk.head hw) (hk.tail hw))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
