module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprArithmetic
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.ArrayShufflePath

/-!
# A finite shuffle on one site number

`shuffle` uses one running position and a digit expression in the extended scope.
Use `shuffleIndex` inside the digit to select its source. The direction is fixed
when constructing the program. Only the states reached by the fold appear in
`shuffle_ok`, `shuffle_eval` and `shuffleInv_eval`. The last two lemmas specialize
the result to the numbered sites of `FiniteCoins.permutation`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Expr

variable {Γ : Scope} {n s b : ℕ} {u : Input} {a : Mem} {v : Γ.Val}
  {count seed : Expr Γ ℕ} {digit : Expr (Γ.push ℕ) ℕ} {inv : Bool}

/-- Digit read at iteration t. -/
def shuffleDigit (inv : Bool) (t : Fin n) : Fin n := if inv then t.rev else t

/-- Index expression to pass to a digit reader. -/
def shuffleIndex (inv : Bool) (count : Expr Γ ℕ) : Expr (Γ.push ℕ) ℕ :=
  if inv then count.lift ℕ - (index ℕ).succ else index ℕ

/-- The reverse scan reads the last digit first. -/
theorem shuffleIndex_eval (hc : count.eval u a v = n) (t : Fin n) (z : ℕ) :
    (shuffleIndex inv count).eval u a (v, t.val, z) = (shuffleDigit inv t).val := by
  cases inv
  · rfl
  change count.eval u a v - (t.val+1) = t.rev.val
  rw [hc, Fin.val_rev]

/-- The loop index plus one never exceeds the count. -/
theorem shuffleIndex_ok (hc : count.ok u a v s b)
    (hb : n ≤ b) (t : Fin n) (z : ℕ) :
    (shuffleIndex inv count).ok u a (v, t.val, z) s b := by
  cases inv
  · exact trivial
  exact ⟨hc, ⟨trivial, trivial⟩, t.isLt.trans_le hb⟩

/-- Swap positions l and r when l ≤ r. -/
def exchange (l r x : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE x l (ifLE l x r x) (ifLE x r (ifLE r x l x) x)

private theorem exchange_eval (l r x : Expr Γ ℕ) (h : l.eval u a v ≤ r.eval u a v) :
    (exchange l r x).eval u a v = Equiv.swap (l.eval u a v) (r.eval u a v) (x.eval u a v) := by
  simp only [exchange, ifLE, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem exchange_ok {l r x : Expr Γ ℕ} (hl : l.ok u a v s b)
    (hr : r.ok u a v s b) (hx : x.ok u a v s b) : (exchange l r x).ok u a v s b := by
  exact ⟨hx, hl, fun _ ↦ ⟨hl, hx, fun _ ↦ hr, fun _ ↦ hx⟩,
    fun _ ↦ ⟨hx, hr, fun _ ↦ ⟨hr, hx, fun _ ↦ hl, fun _ ↦ hx⟩, fun _ ↦ hx⟩⟩

/-- Swap the first entry of the suffix with the selected entry. -/
def shuffleStep (inv : Bool) (count : Expr Γ ℕ) (digit : Expr (Γ.push ℕ) ℕ) :=
  let l := count.lift ℕ - (shuffleIndex inv count).succ
  exchange l (l + digit) (acc ℕ)

/-- Evaluate the permutation (false) or its inverse (true) at a single index. -/
def shuffle (inv : Bool) (count seed : Expr Γ ℕ) (digit : Expr (Γ.push ℕ) ℕ) : Expr Γ ℕ :=
  fold count seed (shuffleStep inv count digit)

/-- Actual accumulator at the start of an iteration. -/
def shuffleState (inv : Bool) (count seed : Expr Γ ℕ) (digit : Expr (Γ.push ℕ) ℕ)
    (u : Input) (a : Mem) (v : Γ.Val) : ℕ → ℕ :=
  seed.scan (shuffleStep inv count digit) u a v

private theorem advance (hc : count.eval u a v = n) (t : Fin n) :
    let z := shuffleState inv count seed digit u a v t.val
    let l := n - ((shuffleDigit inv t).val + 1)
    shuffleState inv count seed digit u a v (t.val+1) =
      Equiv.swap l (l + digit.eval u a (v, t.val, z)) z := by
  let z := shuffleState inv count seed digit u a v t.val
  let l := count.lift ℕ - (shuffleIndex inv count).succ
  have he : l.eval u a (v, t.val, z) = n - ((shuffleDigit inv t).val + 1) := by
    change count.eval u a v - ((shuffleIndex inv count).eval u a (v, t.val, z) + 1) = _
    rw [hc, shuffleIndex_eval hc]
  change (exchange l (l + digit) (acc ℕ)).eval u a (v, t.val, z) = _
  refine (exchange_eval (u := u) (a := a) (v := (v, t.val, z)) l (l + digit) (acc ℕ)
    (Nat.le_add_right _ _)).trans ?_
  change Equiv.swap (l.eval u a (v, t.val, z))
    (l.eval u a (v, t.val, z) + digit.eval u a (v, t.val, z)) z = _
  rw [he]

/-- Only the executed reads need to be safe and return in-range digits. -/
theorem shuffle_ok (hc : count.ok u a v s b) (hs : seed.ok u a v s b)
    (hn : count.eval u a v = n) (hb : n ≤ b)
    (hd : ∀ t : Fin n, let z := shuffleState inv count seed digit u a v t.val
      digit.ok u a (v, t.val, z) s b ∧ digit.eval u a (v, t.val, z) ≤ (shuffleDigit inv t).val) :
    (shuffle inv count seed digit).ok u a v s b := by
  refine ⟨hs, hc, hn.trans_le hb, fun j hj ↦ ?_⟩
  let t : Fin n := ⟨j, hj.trans_eq hn⟩
  let z := shuffleState inv count seed digit u a v j
  let l := count.lift ℕ - (shuffleIndex inv count).succ
  have lim : (shuffleDigit inv t).val < b := (shuffleDigit inv t).isLt.trans_le hb
  have hl : l.ok u a (v, j, z) s b := by
    refine ⟨hc, ⟨shuffleIndex_ok (inv := inv) hc hb t z, trivial⟩, ?_⟩
    change (shuffleIndex inv count).eval u a (v, t.val, z) + 1 ≤ b
    rw [shuffleIndex_eval hn]
    exact lim
  exact exchange_ok hl (r := l + digit) (x := acc ℕ)
    ⟨hl, (hd t).1, (hd t).2.trans lim.le⟩ trivial

variable (d : (j : Fin n) → Fin (j.val + 1)) (i : Fin n)

/-- Increasing digit order implements the permutation exactly. -/
theorem shuffle_eval (hc : count.eval u a v = n) (hs : seed.eval u a v = i.val)
    (hd : ∀ t : Fin n, let z := shuffleState false count seed digit u a v t.val
      digit.eval u a (v, t.val, z) = (d t).val) :
    (shuffle false count seed digit).eval u a v = (FiniteCoins.shuffle n d i).val := by
  have path (j : ℕ) (hj : j ≤ n) :
      shuffleState false count seed digit u a v j = FiniteCoins.shufflePath d i.val j := by
    induction j with
    | zero => exact hs
    | succ j ih =>
      have e := advance (inv := false) (seed := seed) (digit := digit) hc ⟨j,hj⟩
      rw [e, hd ⟨j,hj⟩, ih (by omega), FiniteCoins.shufflePath_step d _ hj]
      rfl
  change shuffleState false count seed digit u a v (count.eval u a v) = _
  rw [hc, path n le_rfl, FiniteCoins.shufflePath_end]

/-- Decreasing digit order follows the forward path from its endpoint to its start. -/
theorem shuffleInv_eval (hc : count.eval u a v = n) (hs : seed.eval u a v = i.val)
    (hd : ∀ t : Fin n, let z := shuffleState true count seed digit u a v t.val
      digit.eval u a (v, t.val, z) = (d t.rev).val) :
    (shuffle true count seed digit).eval u a v = ((FiniteCoins.shuffle n d).symm i).val := by
  let x := ((FiniteCoins.shuffle n d).symm i).val
  have path (j : ℕ) (hj : j ≤ n) :
      shuffleState true count seed digit u a v j = FiniteCoins.shufflePath d x (n-j) := by
    induction j with
    | zero =>
      unfold x
      rw [Nat.sub_zero, FiniteCoins.shufflePath_end, Equiv.apply_symm_apply]
      exact hs
    | succ j ih =>
      let t : Fin n := ⟨j,hj⟩
      have e := advance (inv := true) (seed := seed) (digit := digit) hc t
      have h₁ : n-j = t.rev.val+1 := by rw [Fin.val_rev]; unfold t; dsimp; omega
      have h₂ : n-(j+1) = t.rev.val := rfl
      change shuffleState true count seed digit u a v (t.val+1) = _
      rw [e, hd t, ih (by omega), h₁, FiniteCoins.shufflePath_step d _ t.rev.isLt, h₂]
      exact Equiv.swap_apply_self _ _ _
  change shuffleState true count seed digit u a v (count.eval u a v) = _
  rw [hc, path n le_rfl, Nat.sub_self]
  rfl

variable {X : Type} (k : ℕ) (sites : Fin n ≃ X) (w : Fin n × Fin (FiniteCoins.width k) → Fin 2)
  (x : X)

/-- Application on a site numbered by the given enumeration. -/
theorem permutation_eval (hc : count.eval u a v = n) (hs : seed.eval u a v = (sites.symm x).val)
    (hd : ∀ t : Fin n, let z := shuffleState false count seed digit u a v t.val
      digit.eval u a (v, t.val, z) =
        (FiniteCoins.pick k (Nat.succ_pos t.val) fun j ↦ w (t,j)).val) :
    (shuffle false count seed digit).eval u a v =
      (sites.symm (FiniteCoins.permutation k sites w x)).val := by
  rw [FiniteCoins.permutation, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact shuffle_eval _ _ hc hs hd

/-- Inverse application on the same numbering. -/
theorem permutationInv_eval (hc : count.eval u a v = n) (hs : seed.eval u a v = (sites.symm x).val)
    (hd : ∀ t : Fin n, let z := shuffleState true count seed digit u a v t.val
      digit.eval u a (v, t.val, z) =
        (FiniteCoins.pick k (Nat.succ_pos t.rev.val) fun j ↦ w (t.rev,j)).val) :
    (shuffle true count seed digit).eval u a v =
      (sites.symm ((FiniteCoins.permutation k sites w).symm x)).val := by
  let d := fun t : Fin n ↦ FiniteCoins.pick k (Nat.succ_pos t.val) fun j ↦ w (t,j)
  change _ = (sites.symm (sites (((FiniteCoins.shuffle n d).symm) (sites.symm x)))).val
  rw [Equiv.symm_apply_apply]
  exact shuffleInv_eval d _ hc hs hd

end OnlineMetricMatching.PathAllocation.LocalArrays.Expr
