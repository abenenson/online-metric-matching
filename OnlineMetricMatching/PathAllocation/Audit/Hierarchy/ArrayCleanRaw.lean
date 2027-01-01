module

public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanSites
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRaw

/-!
# Clean tape reads and hierarchy names

The tape word uses an indexed sum. The permutation, center selection and
suffix comparison use natural accumulators. Thus the same rules apply to
both shuffle directions and to every surrounding scope.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {r i q j x y count len : Expr Γ ℕ}

/-- The common stride of the tape address fields. -/
theorem coin_side : Clean s (ArrayCoinWords.side (Γ := Γ)) :=
  (lit 256).mul k.succ

/-- Pack the run, level, slot and bit indices. -/
theorem coin_offset (hr : Clean s r) (hi : Clean s i) (hq : Clean s q) (hj : Clean s j) :
    Clean s (ArrayCoinWords.offset r i q j) :=
  (((((hr.mul coin_side).add hi).mul coin_side).add hq).mul coin_side).add hj

/-- Read one bit and weight it by its place value. -/
theorem coin_term (hr : Clean s r) (hi : Clean s i) (hq : Clean s q) (hj : Clean s j) :
    Clean s (ArrayCoinWords.term r i q j) :=
  ifLE (hr.coin_offset hi hq hj).cache ((lit 1).cast.div (lit 2).cast)
    (lit 0) ((lit 2).powN hj)

/-- Sum the bit contributions without exposing the running total. -/
theorem coin_word (hr : Clean s r) (hi : Clean s i) (hq : Clean s q) (hl : Clean s len) :
    Clean s (ArrayCoinWords.word r i q len) :=
  hl.sumN (hr.outer.coin_term hi.outer hq.outer idx)

/-- Scale a word and scan for the bounded floor. -/
theorem coin_pick (hr : Clean s r) (hi : Clean s i) (hq : Clean s q) (hl : Clean s len)
    (hc : Clean s count) : Clean s (ArrayCoinWords.pick r i q len count) :=
  (((hr.coin_word hi hq hl).cast.mulR hc.cast).div ((lit 2).powN hl).cast).floorUpTo hc

/-- Read the ensemble choice at the supplied width. -/
theorem coin_ensemble (hr : Clean s r) (hl : Clean s len) :
    Clean s (ArrayCoinWords.ensemble r len) :=
  hr.coin_pick (lit 0) (lit 0) hl (k.powN (lit 32))

/-- Read the radius word at a zero-based level. -/
theorem coin_radius (hr : Clean s r) (hi : Clean s i) :
    Clean s (ArrayCoinWords.radius r i) :=
  hr.coin_word hi.succ (lit 0) ((lit 2).mul hi.pred)

/-- Read the shuffle digit at a zero-based position. -/
theorem coin_digit (hr : Clean s r) (hi : Clean s i) (hj : Clean s j) (hl : Clean s len) :
    Clean s (ArrayCoinWords.digit r i j len) :=
  hr.coin_pick hi.succ hj.succ hl hj.succ

/-- The digit index runs in either direction. -/
theorem shuffleIndex (inv : Bool) (hc : Clean s count) :
    Clean s (Expr.shuffleIndex inv count) := by
  cases inv
  · exact index ℕ
  · exact (hc.lift ℕ).sub (index ℕ).succ

/-- Exchange the two distinguished positions. -/
theorem exchange (hi : Clean s i) (hj : Clean s j) (hx : Clean s x) :
    Clean s (Expr.exchange i j x) :=
  ifLE hx hi (ifLE hi hx hj hx) (ifLE hx hj (ifLE hj hx hi hx) hx)

variable {digit : Expr (Γ.push ℕ) ℕ}

/-- The current position is the natural accumulator. -/
theorem shuffleStep (inv : Bool) (hc : Clean s count) (hd : Clean s digit) :
    Clean s (Expr.shuffleStep inv count digit) := by
  have hl := (hc.lift ℕ).sub (hc.shuffleIndex inv).succ
  exact hl.exchange (hl.add hd) (acc ℕ)

/-- A single certificate covers the permutation and its inverse. -/
theorem shuffle (inv : Bool) (hc : Clean s count) (hx : Clean s x) (hd : Clean s digit) :
    Clean s (Expr.shuffle inv count x digit) :=
  hc.foldN hx (hc.shuffleStep inv hd)

/-- Apply the sampled permutation at a given level. -/
theorem draw_rank (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) (hc : Clean s count) :
    Clean s (ArrayDraw.rank r i x count) :=
  hc.shuffle false hx ((hr.lift ℕ).coin_digit (hi.lift ℕ) (index ℕ) width)

/-- Include the lower endpoint of the sampled radius interval. -/
theorem draw_radius (hr : Clean s r) (hi : Clean s i) :
    Clean s (ArrayDraw.radius r i) :=
  ifLE hi (lit 0) (lit 0) ((hr.coin_radius hi).add ((lit 4).powN hi.pred))

/-- Read the ensemble choice at the program's width. -/
theorem draw_ensemble (hr : Clean s r) : Clean s (ArrayDraw.ensemble r) :=
  hr.coin_ensemble width

/-- Compare a candidate with the current winner inside the sampled radius. -/
theorem raw_update (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) (hj : Clean s j)
    (hy : Clean s y) : Clean s (ArrayRaw.update r i x j y) :=
  ifLE (hx.sites hj) (hr.draw_radius hi)
    (ifLE (hr.draw_rank hi hy siteCount) (hr.draw_rank hi hj siteCount) hy hj) hy

/-- Select the center of a raw cell by scanning the sites. -/
theorem raw_raw (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) :
    Clean s (ArrayRaw.raw r i x) :=
  siteCount.foldN hx ((hr.lift ℕ).raw_update (hi.lift ℕ) (hx.lift ℕ) (index ℕ) (acc ℕ))

/-- Compare two raw center numbers. -/
theorem raw_sameRaw (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayRaw.sameRaw r i x y) := by
  have hp := hr.raw_raw hi hx
  have hq := hr.raw_raw hi hy
  exact ifLE hp hq (hq.indicator hp) (lit 0)

/-- Update the suffix comparison at the current level. -/
theorem raw_checkLevel (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) (hy : Clean s y)
    (hj : Clean s j) (hq : Clean s q) : Clean s (ArrayRaw.checkLevel r i x y j q) :=
  ifLE hi hj (ifLE (lit 1) (hr.raw_sameRaw hj hx hy) hq (lit 0)) hq

/-- Number of sampled levels. -/
theorem raw_levels : Clean s (ArrayRaw.levels (Γ := Γ)) := topLevel.succ

/-- Compare all raw names in the suffix defining a refined cell. -/
theorem raw_sameRefined (hr : Clean s r) (hi : Clean s i) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayRaw.sameRefined r i x y) :=
  raw_levels.foldN (lit 1) ((hr.lift ℕ).raw_checkLevel (hi.lift ℕ) (hx.lift ℕ)
    (hy.lift ℕ) (index ℕ) (acc ℕ))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
