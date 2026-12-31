module

public import OnlineMetricMatching.RunningTime.GuideTables.Populate
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# A polynomial in the number of copies

The workspace stride can be any fixed polynomial in k. The following
normalization accounts for all dispatch, addressing and arithmetic costs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma time_eq (M : ℕ) : time M =
    9038 + 228*M + 84218*M^2 + 259817*M^3 + 104858*M^4 + 3154*M^5 + 328*M^6 := by
  simp only [time,fillTime,rowTime,entryTime,slopes,stops,prices,fullPrice,pricedSplit,
    slope,basic,contribution,inWindow,incident,turnAt,stopWeight,stopPart,squarePeriod,serves,
    cutAt,coin,scalarExpr,cubeExpr,rateExpr,cell,site,block,reg,lit,load,fetch,cast,plus,times,
    sumR,prodR,ratio,logarithm,leBit,dyadic,hinges,total,binary,unary,one,unitCost]
  ring

lemma time_poly {m : ℕ → ℕ} (hm : Poly m) : Poly (fun k ↦ time (m k)) := by
  simp only [time_eq]
  exact (((((((Poly.const _).add ((Poly.const _).mul hm)).add
    ((Poly.const _).mul (hm.pow 2))).add ((Poly.const _).mul (hm.pow 3))).add
    ((Poly.const _).mul (hm.pow 4))).add ((Poly.const _).mul (hm.pow 5))).add
    ((Poly.const _).mul (hm.pow 6)))

end OnlineMetricMatching.RunningTime.RAM.Tables
