module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.ArrayCoinWordsBounds

/-!
# Matching the two sampled runs

Use `ensemble_eval`, `radius_eval` and `digit_eval` with the size and cache fields of
`LocalArrays.Input.Describes`. The tape may extend past the end of the machine cache.
The last theorem reads a single digit back through the inverse shuffle, for any site
numbering. No construction of a permutation is needed in the expression language.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCoinWords
open LocalArrays

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val}
  {r i j len : Expr Γ ℕ} {k n N T : ℕ} {X : Type}
  {ω : RunningTime.Tape T}

/-- The expression address specializes to the injection used by the finite draw. -/
theorem offset_fields {l q t : Expr Γ ℕ} (z : FiniteCoins.Address k n N)
    (hu : u.k = k) (hr : r.eval u a v = z.1.val)
    (hf : (l.eval u a v, q.eval u a v, t.eval u a v) = FiniteCoins.fields z.2) :
    (offset r l q t).eval u a v = FiniteCoins.offset z := by
  rw [offset_eval, hu, hr]
  rw [FiniteCoins.offset, ← hf]
  rfl

variable (hk : 0 < k) (hn : n ≤ k) (hN : N ≤ 3*k) (ht : (k+1)^29 ≤ T)
  (sites : Fin n ≃ X) (hu : u.k = k)
  (hc : ∀ t : Fin T, t.val < (k+1)^29 → u.cache t.val = max 0 (min 1 (ω t)))

include hu hc in
/-- A contiguous slot agrees bit for bit with the injected tape coordinates.
The read bound uses the cache size even when the ambient tape is larger. -/
theorem cacheWord_eq (run : Fin 2) {l q d : ℕ} (f : Fin d → FiniteCoins.RunBit k n N)
    (hf : ∀ t, FiniteCoins.fields (f t) = (l, q, t.val)) :
    cacheWord u run.val l q d =
      fun t ↦ FiniteCoins.bits (FiniteCoins.layout hk hn hN ht) ω (run, f t) := by
  funext t
  let z : FiniteCoins.Address k n N := (run, f t)
  have hsize : FiniteCoins.offset z < (k+1)^29 :=
    (FiniteCoins.layout hk hn hN le_rfl z).isLt
  have he : address u.k run.val l q t.val = FiniteCoins.offset z := by
    rw [hu]
    unfold z
    simp only [FiniteCoins.offset, hf, address]
  unfold cacheWord
  rw [he]
  exact congrArg readBit (hc (FiniteCoins.layout hk hn hN ht z) hsize)

include hu hc in
/-- The row slot is at level zero, slot zero, in either run. -/
theorem ensemble_eval (run : Fin 2) (er : r.eval u a v = run.val)
    (ew : len.eval u a v = FiniteCoins.width k) :
    (ensemble r len).eval u a v = (FiniteCoins.draw hk hn hN ht sites ω run).1.val := by
  have pos : 0 < u.k^32 := by rw [hu]; positivity
  unfold ensemble
  rw [pick_eval (show 0 < (Expr.k.powN (Expr.lit 32)).eval u a v from pos)]
  change (finFunctionFinEquiv (cacheWord u (r.eval u a v) 0 0 (len.eval u a v))).val *
    u.k^32 / 2 ^ len.eval u a v = _
  rw [er, ew, hu, cacheWord_eq hk hn hN ht hu hc run
    (fun t : Fin (FiniteCoins.width k) ↦ Sum.inl t) (l := 0) (q := 0) (fun _ ↦ rfl)]
  rfl

include hu hc in
/-- Radius sampling is exact, also at levels zero and one. -/
theorem radius_eval (run : Fin 2) (level : Fin N) (er : r.eval u a v = run.val)
    (ei : i.eval u a v = level.val) :
    (radius r i).eval u a v = ((FiniteCoins.draw hk hn hN ht sites ω run).2 level).1.val := by
  unfold radius
  rw [word_eval]
  change (finFunctionFinEquiv (cacheWord u (r.eval u a v) (i.eval u a v + 1) 0
    (2 * (i.eval u a v - 1)))).val = _
  rw [er, ei, cacheWord_eq hk hn hN ht hu hc run
    (fun t : Fin (2 * (level.val-1)) ↦ Sum.inr ⟨level, Sum.inl t⟩)
    (l := level.val+1) (q := 0) (fun _ ↦ rfl)]
  rfl

include hu hc in
/-- The categorical digit used by the finite shuffle. -/
theorem digit_pick_eval (run : Fin 2) (level : Fin N) (site : Fin n)
    (er : r.eval u a v = run.val) (ei : i.eval u a v = level.val)
    (ej : j.eval u a v = site.val) (ew : len.eval u a v = FiniteCoins.width k) :
    (digit r i j len).eval u a v =
      (FiniteCoins.pick k (Nat.succ_pos site.val) fun t ↦
        FiniteCoins.bits (FiniteCoins.layout hk hn hN ht) ω
          (run, .inr ⟨level, .inr (site, t)⟩)).val := by
  unfold digit
  rw [pick_eval (show 0 < j.succ.eval u a v from Nat.succ_pos _)]
  change (finFunctionFinEquiv (cacheWord u (r.eval u a v) (i.eval u a v + 1)
    (j.eval u a v + 1) (len.eval u a v))).val * (j.eval u a v + 1) / 2 ^ len.eval u a v = _
  rw [er, ei, ej, ew, cacheWord_eq hk hn hN ht hu hc run
    (fun t : Fin (FiniteCoins.width k) ↦ Sum.inr ⟨level, Sum.inr (site, t)⟩)
    (l := level.val+1) (q := site.val+1) (fun _ ↦ rfl)]
  rfl

include hu hc in
/-- Extract exactly the same digit from the permutation returned by the sampled run. -/
theorem digit_eval (run : Fin 2) (level : Fin N) (site : Fin n)
    (er : r.eval u a v = run.val) (ei : i.eval u a v = level.val)
    (ej : j.eval u a v = site.val) (ew : len.eval u a v = FiniteCoins.width k) :
    (digit r i j len).eval u a v =
      ((FiniteCoins.shuffle n).symm (sites.permCongr.symm
        ((FiniteCoins.draw hk hn hN ht sites ω run).2 level).2) site).val := by
  rw [digit_pick_eval hk hn hN ht hu hc run level site er ei ej ew]
  simp only [FiniteCoins.draw, FiniteCoins.sample, FiniteCoins.run, FiniteCoins.level,
    FiniteCoins.permutation, Equiv.symm_apply_apply]

end OnlineMetricMatching.PathAllocation.ArrayCoinWords
