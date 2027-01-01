module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.ArrayCoinWords
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.ArrayShuffle

/-!
# Reading a sampled hierarchy in local arrays

The three expressions use the same run number and cache layout. `rank_eval` numbers
both the input site and its image using the supplied equivalence. `radius_eval`
includes the lower endpoint of the radius interval, and `ensemble_eval` reads the row.
Their safety bounds use one polynomial and require no hypothesis on the cache contents.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayDraw
open LocalArrays RunningTime.RAM

variable {Γ : Scope}

/-- Apply the level permutation to a site number, reading one digit per iteration. -/
def rank (run level x count : Expr Γ ℕ) : Expr Γ ℕ :=
  Expr.shuffle false count x
    (ArrayCoinWords.digit (run.lift ℕ) (level.lift ℕ) (Expr.index ℕ) Expr.width)

/-- Level zero has radius zero. At a positive level add the scale to the sampled offset. -/
def radius (run level : Expr Γ ℕ) : Expr Γ ℕ :=
  Expr.ifLE level (Expr.lit 0) (Expr.lit 0)
    ((ArrayCoinWords.radius run level).add ((Expr.lit 4).powN level.pred))

/-- The ensemble row selected for this run. -/
def ensemble (run : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayCoinWords.ensemble run Expr.width

/-- Common bound for the scale and word computations. -/
def budget (k : ℕ) := Expr.scaleBudget k + ArrayCoinWords.budget k

/-- The bound depends polynomially on the number of copies. -/
theorem budget_poly : Poly budget := by
  have succPoly := Poly.input.add (Poly.const 1)
  exact (((Poly.const 52).mul succPoly).add ((Poly.const 2).mul
    (Poly.pow 2 Poly.input))).add (Poly.pow 105 succPoly)

variable {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}
  {r i x count : Expr Γ ℕ}

section Evaluation

variable {k T : ℕ} {X : Type} [Fintype X] {ω : RunningTime.Tape T}
  (hk : 0 < k) (hn : Fintype.card X ≤ k) (hN : topLevel k + 1 ≤ 3*k)
  (ht : (k+1)^29 ≤ T) (sites : Fin (Fintype.card X) ≃ X)
  (hu : u.k = k)
  (hc : ∀ t : Fin T, t.val < (k+1)^29 → u.cache t.val = max 0 (min 1 (ω t)))
  (run : Fin 2) (level : Fin (topLevel k + 1))

include hu hc

/-- Rank is the numbered image under the forward permutation of the sampled level. -/
theorem rank_eval (y : X) (er : r.eval u a v = run.val) (ei : i.eval u a v = level.val)
    (ex : x.eval u a v = (sites.symm y).val) (ec : count.eval u a v = Fintype.card X) :
    (rank r i x count).eval u a v =
      (sites.symm (((FiniteCoins.draw hk hn hN ht sites ω run).2 level).2 y)).val := by
  let w := fun p : Fin (Fintype.card X) × Fin (FiniteCoins.width k) ↦
    FiniteCoins.bits (FiniteCoins.layout hk hn hN ht) ω (run, .inr ⟨level, .inr p⟩)
  unfold rank
  refine Expr.permutation_eval k sites w y ec ex (digit :=
    ArrayCoinWords.digit (r.lift ℕ) (i.lift ℕ) (Expr.index ℕ) Expr.width) ?_
  intro t z
  refine ArrayCoinWords.digit_pick_eval hk hn hN ht hu hc run level t
    (r := r.lift ℕ) (i := i.lift ℕ) (j := Expr.index ℕ) (len := Expr.width)
    ?_ ?_ ?_ ?_
  · exact er
  · exact ei
  · rfl
  · exact congrArg FiniteCoins.width hu

/-- The full radius agrees with the sampled metric radius at every level. -/
theorem radius_eval (er : r.eval u a v = run.val) (ei : i.eval u a v = level.val) :
    (radius r i).eval u a v =
      SiteMetric.radius ((FiniteCoins.draw hk hn hN ht sites ω run).2 level) := by
  change (if i.eval u a v ≤ 0 then 0 else
    (ArrayCoinWords.radius r i).eval u a v + 4 ^ (i.eval u a v - 1)) = _
  rw [ArrayCoinWords.radius_eval hk hn hN ht sites hu hc run level er ei, ei]
  simp only [Nat.le_zero, SiteMetric.radius, Nat.add_comm]

/-- The row uses the same tape as the two level expressions. -/
theorem ensemble_eval (er : r.eval u a v = run.val) :
    (ensemble r).eval u a v = (FiniteCoins.draw hk hn hN ht sites ω run).1.val := by
  exact ArrayCoinWords.ensemble_eval hk hn hN ht sites hu hc run er
    (len := Expr.width) (congrArg FiniteCoins.width hu)

end Evaluation

section Safety

variable (hk : 0 < u.k) (hb : budget u.k ≤ b)
  (hr : r.ok u a v s b) (hi : i.ok u a v s b)
  (er : r.eval u a v < 2) (ei : i.eval u a v ≤ topLevel u.k)

include hk hb hr er

/-- Reading the ensemble needs only a valid run. -/
theorem ensemble_ok : (ensemble r).ok u a v s b := by
  have hw : ArrayCoinWords.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  have hs : Expr.scaleBudget u.k ≤ b := (Nat.le_add_right ..).trans hb
  exact ArrayCoinWords.ensemble_ok hk hw hr (Expr.width_ok hs) er rfl

include hi ei

/-- The offset and all intermediate powers fit the same budget as the decoder. -/
theorem radius_ok : (radius r i).ok u a v s b := by
  have hw : ArrayCoinWords.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  have hs : Expr.scaleBudget u.k ≤ b := (Nat.le_add_right ..).trans hb
  unfold Expr.scaleBudget at hs
  have hl := FiniteCoins.levels_le hk
  have hp := (ArrayCoinWords.radius_pow_le hk ei).trans hw
  rw [pow_mul] at hp
  have hpow : 4 ^ (i.eval u a v - 1) ≤ b := hp
  refine ⟨hi, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun _ ↦
    ⟨ArrayCoinWords.radius_ok hk hw hr hi er ei, ?_, hpow⟩⟩
  exact ⟨by omega, show 4 ≤ b by omega, ⟨hi, trivial⟩,
    show i.eval u a v - 1 ≤ b by omega, show 4 ≤ b by omega,
    fun j hj ↦ (Nat.pow_le_pow_right (by decide : 0 < 4) hj.le).trans hpow⟩

/-- Each loop index is a valid digit position. Safety is independent of the seed value. -/
theorem rank_ok (hx : x.ok u a v s b) (hcount : count.ok u a v s b)
    (ec : count.eval u a v ≤ u.k) : (rank r i x count).ok u a v s b := by
  have hw : ArrayCoinWords.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  have hs : Expr.scaleBudget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have size : u.k ≤ b := by unfold Expr.scaleBudget at hs; omega
  have hl : i.eval u a v < 3*u.k := (Nat.lt_succ_of_le ei).trans_le (FiniteCoins.levels_le hk)
  unfold rank
  refine Expr.shuffle_ok hcount hx rfl (ec.trans size) ?_
  intro t z
  constructor
  · exact ArrayCoinWords.digit_ok hk hw hr hi trivial (Expr.width_ok hs) er hl
      (t.isLt.trans_le ec) rfl
  unfold ArrayCoinWords.digit
  rw [ArrayCoinWords.pick_eval (show 0 < ((Expr.index ℕ).succ).eval u a (v, t.val, z)
    from Nat.succ_pos t.val)]
  exact Nat.le_of_lt_succ (Fin.isLt _)

end Safety

end OnlineMetricMatching.PathAllocation.ArrayDraw
