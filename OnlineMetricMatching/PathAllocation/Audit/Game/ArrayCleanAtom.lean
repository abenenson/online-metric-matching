module

public import OnlineMetricMatching.PathAllocation.Audit.Game.ArrayCleanAtomPacket
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtom

/-!
# Syntax certificates for reward arithmetic and weighted atoms

`Clean.reward_logPartial` uses an indexed sum whose powers are independent of
the running total. `Clean.atom_weighted` combines the resulting slope rules
with three packet certificates, without evaluating the packets.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

open ArrayAtom

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ} {N L D : Expr Γ ℕ}
  {x β p t δ ω y : Expr Γ ℝ}

/-- Under the sum, the index controls both the exponent and the denominator. -/
theorem reward_logPartial (hx : Clean s x) (hn : Clean s N) :
    Clean s (x.logPartial N) :=
  hn.sum ((((reward_lit 1).subR hx.outer).powR idx.succ).div (idx.cast.addR (reward_lit 1)))

/-- Both branches of the logarithm enclosure have certified code. -/
theorem reward_logUpper (hx : Clean s x) (hn : Clean s N) :
    Clean s (x.logUpper N) :=
  let inv := (reward_lit 1).div hx
  let rem := (reward_lit 1).div ((hn.cast.addR (reward_lit 1)).mulR inv)
  hx.ifLE (reward_lit 1) ((reward_lit 0).subR (hx.reward_logPartial hn))
    ((inv.reward_logPartial hn).addR rem)

theorem reward_psi (ht : Clean s t) : Clean s t.psi :=
  ((reward_lit 2).addR ht).subR ((ht.powLitR 2).div (reward_lit 4))

/-- Include both endpoint tests and the interior tail derivative. -/
theorem reward_tailApprox (hn : Clean s N) (hb : Clean s β) (hp : Clean s p)
    (ht : Clean s t) : Clean s (N.tailApprox β p t) :=
  let logs := (((reward_lit 1).subR hp).reward_logUpper hn).subR (hp.reward_logUpper hn)
  let tilt := (reward_lit 1).subR ((reward_lit 2).mulR hp)
  let slope := (ht.addR (((reward_lit 100).div hb).mulR logs)).addR
    ((hb.mulR ht.reward_psi).mulR tilt)
  hp.ifLE (reward_lit 0) (reward_lit 0) ((reward_lit 1).ifLE hp (reward_lit 0) slope)

/-- The offer derivative uses a logarithm of twice the weight and one of the flow. -/
theorem reward_offerApprox (hn : Clean s N) (hd : Clean s δ) (hw : Clean s ω)
    (hy : Clean s y) (ht : Clean s t) : Clean s (N.offerApprox δ ω y t) :=
  let logs := ((((reward_lit 2).mulR hw).reward_logUpper hn).addR (reward_lit 1)).subR
    (hy.reward_logUpper hn)
  let correction := ((reward_lit 2).addR ht).subR ((hd.mulR (ht.powLitR 2)).div (reward_lit 2))
  hy.ifLE (reward_lit 0) (reward_lit 0) ((((reward_lit 100).div hd).mulR logs).addR correction)

/-- The same unsigned offset supplies the shift and the ceiling search limit. -/
theorem reward_roundUp (hl : Clean s L) (hd : Clean s D) (hx : Clean s x) :
    Clean s (Expr.roundUp L D x) :=
  let m := hl.mul hd
  let i := ((hx.mulR hd.cast).addR m.cast).ceilUpTo (m.add m)
  (i.cast.subR m.cast).div hd.cast

theorem atom_absSign (hx : Clean s x) : Clean s (absSign x) :=
  hx.ifLE (reward_lit 0) ((reward_lit 0).ifLE hx (reward_lit 0) (reward_lit 1))
    ((reward_lit 0).subR (reward_lit 1))

theorem atom_posSign (hx : Clean s x) : Clean s (posSign x) :=
  hx.ifLE (reward_lit 0) (reward_lit 0) ((reward_lit 0).subR (reward_lit 1))

/-- Certify a weighted slope coordinate from the current, probe and uniform packets. -/
theorem atom_weighted {q r z : Packet Γ} (hn : Clean s N) (hq : Packet.Clean s q)
    (hr : Packet.Clean s r) (hz : Packet.Clean s z) : Clean s (weighted N q r z) :=
  let dx := hr.x.subR hz.x
  let dy := hr.y.subR hz.y
  let one := reward_lit (Γ := Γ) (s := s) 1
  let tailX := hn.reward_tailApprox hq.param hq.x hq.y
  let tailY := hq.x.addR ((hq.param.mulR (one.subR (hq.y.div (reward_lit 2)))).mulR
    (hq.x.mulR (one.subR hq.x)))
  let offerX := hn.reward_offerApprox hq.param hq.weight hq.x hq.y
  let offerY := (one.subR (hq.param.mulR hq.y)).mulR hq.x
  let smooth := hq.tag.ifLE (lit 3) ((tailX.mulR dx).addR (tailY.mulR dy))
    ((offerX.mulR dx).addR (offerY.mulR dy))
  hq.c.mulR (hq.tag.ifLE (lit 0) dx (hq.tag.ifLE (lit 1) (hq.x.atom_absSign.mulR dx)
    (hq.tag.ifLE (lit 2) (hq.x.atom_posSign.mulR dx) smooth)))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
