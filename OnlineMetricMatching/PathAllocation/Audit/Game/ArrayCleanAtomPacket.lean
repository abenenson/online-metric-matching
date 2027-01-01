module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomPacket

/-!
# Syntax certificates for atom packets

`ArrayAtom.Packet.Clean` tracks every field, including unused fields and both
branches of a comparison. It is independent of the point read by the packet.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}

/-- A reward literal is a cast of a natural literal. -/
theorem LocalArrays.Clean.reward_lit (k : ℕ) : Clean s (Expr.rewardLit (Γ := Γ) k) :=
  (Clean.lit k).cast

namespace ArrayAtom.Packet

/-- The six expressions have tame code and direct real writes in the same scope. -/
structure Clean (s : ℕ) (q : Packet Γ) : Prop where
  tag : LocalArrays.Clean s q.tag
  c : LocalArrays.Clean s q.c
  param : LocalArrays.Clean s q.param
  weight : LocalArrays.Clean s q.weight
  x : LocalArrays.Clean s q.x
  y : LocalArrays.Clean s q.y

namespace Clean

open LocalArrays.Clean (lit reward_lit)

variable {C P W X Y : Expr Γ ℝ} {q r : Packet Γ}

theorem affine (hc : LocalArrays.Clean s C) (hx : LocalArrays.Clean s X) :
    Clean s (.affine C X) :=
  ⟨lit 0, hc, reward_lit 0, reward_lit 0, hx, reward_lit 0⟩

theorem negAbs (hc : LocalArrays.Clean s C) (hx : LocalArrays.Clean s X) :
    Clean s (.negAbs C X) :=
  ⟨lit 1, hc, reward_lit 0, reward_lit 0, hx, reward_lit 0⟩

theorem negPos (hc : LocalArrays.Clean s C) (hx : LocalArrays.Clean s X) :
    Clean s (.negPos C X) :=
  ⟨lit 2, hc, reward_lit 0, reward_lit 0, hx, reward_lit 0⟩

theorem tail (hc : LocalArrays.Clean s C) (hp : LocalArrays.Clean s P)
    (hx : LocalArrays.Clean s X) (hy : LocalArrays.Clean s Y) :
    Clean s (.tail C P X Y) :=
  ⟨lit 3, hc, hp, reward_lit 0, hx, hy⟩

theorem offer (hc : LocalArrays.Clean s C) (hp : LocalArrays.Clean s P)
    (hw : LocalArrays.Clean s W) (hx : LocalArrays.Clean s X) (hy : LocalArrays.Clean s Y) :
    Clean s (.offer C P W X Y) :=
  ⟨lit 4, hc, hp, hw, hx, hy⟩

/-- Move all fields under a fresh summation index. -/
theorem outer (hq : Clean s q) : Clean s q.outer :=
  ⟨hq.tag.outer, hq.c.outer, hq.param.outer, hq.weight.outer, hq.x.outer, hq.y.outer⟩

/-- A comparison in either bank selects between two certified packets. -/
theorem ifLE {α : Type} [Bank α] [ValueHeight α] [LE α] [DecidableLE α] [Expr.Compare α]
    {l r' : Expr Γ α} (hl : LocalArrays.Clean s l) (hr : LocalArrays.Clean s r')
    (ht : Clean s q) (hf : Clean s r) : Clean s (.ifLE l r' q r) :=
  ⟨hl.ifLE hr ht.tag hf.tag, hl.ifLE hr ht.c hf.c, hl.ifLE hr ht.param hf.param,
    hl.ifLE hr ht.weight hf.weight, hl.ifLE hr ht.x hf.x, hl.ifLE hr ht.y hf.y⟩

end Clean

end ArrayAtom.Packet

end OnlineMetricMatching.PathAllocation
