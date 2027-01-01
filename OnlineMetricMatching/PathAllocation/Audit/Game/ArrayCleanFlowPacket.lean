module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanAtomPacket
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanFlowMass
public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanPointPrice
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayFlowPacket

/-!
# Code certificates for the flow packet

`flowPacket_packet` certifies all six fields of the packet selected by a clean
key. The row comparison checks both the reward and the capacity penalty.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayGamePoint (Env)
open ArrayAtom (Packet)

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {E : Env Γ} (h : E.Clean s)
  {v o i col key : Expr Γ ℕ}

include h

theorem flowPacket_quote (hv : Clean s v) (hi : Clean s i) :
    Clean s (ArrayFlowPacket.quote E v i) :=
  ((h.price (h.run.routeSteps_src hv hi)).subR
    (h.price (h.run.routeSteps_dst hv hi))).div (h.run.routeSteps_len hv hi)

theorem flowPacket_reward (hv : Clean s v) (ho : Clean s o) (hi : Clean s i) :
    Packet.Clean s (ArrayFlowPacket.reward E v o i) :=
  Packet.Clean.offer ((h.run.support_factor hv).mulR (h.run.routeSteps_step hv hi))
    budget_delta (h.run.offerEdge_weight hv ho) (flowMass_pathMass h hv ho hi)
    (flowPacket_quote h hv hi)

theorem flowPacket_width : Clean s (ArrayFlowPacket.width E) :=
  h.run.support_verts.size.add siteCount

theorem flowPacket_row (hv : Clean s v) (hc : Clean s col) :
    Packet.Clean s (ArrayFlowPacket.row E v col) := by
  have hw := flowPacket_width h
  have cut := h.rows.offer_code.size.mul hw
  exact Packet.Clean.ifLE cut hc
    (Packet.Clean.negPos controls_B₂.cast (flowMass_margin h hv (hc.sub cut)))
    (flowPacket_reward h hv (hc.head hw) (hc.tail hw))

/-- Decode the key using the physical row size, including its padding. -/
theorem flowPacket_packet (hk : Clean s key) :
    Packet.Clean s (ArrayFlowPacket.packet E key) := by
  have stride := (flowRow h.run.support_verts h.rows.offer_code siteCount).size
  exact flowPacket_row h (hk.head stride) (hk.tail stride)

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
