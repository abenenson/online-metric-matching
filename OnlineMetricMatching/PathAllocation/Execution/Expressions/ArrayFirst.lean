module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScriptMove

/-!
# Left-to-right searches in array expressions

The accumulator is the first success in the prefix, or the prefix length if
there has been none. Thus a fallback can coincide with any valid index.
`first_spec` and `all_spec` use the numbering supplied by the caller.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFirst

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator acc index)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b n r d : ℕ}
  {count fallback : Expr Γ ℕ} {test : Expr Γ.indexed ℕ}

/-- Advance only while every test so far has failed. -/
def sentinel (count : Expr Γ ℕ) (test : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  count.fold (lit 0) (ifLE (index ℕ) (acc ℕ)
    (ifLE test.summand (lit 0) (index ℕ).succ (index ℕ)) (acc ℕ))

/-- Replace the end marker with an arbitrary natural expression. -/
def first (count fallback : Expr Γ ℕ) (test : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  ifLE count (sentinel count test) fallback (sentinel count test)

/-- All tests pass exactly when the scan for a zero runs to the end. -/
def all (count : Expr Γ ℕ) (test : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  indicator count (sentinel count (indicator test (lit 0)))

/-- Identify the end marker or the first successful index. The prefix
accumulator never exceeds the current prefix length, itself at most `b`. -/
theorem sentinel_spec (p : ℕ → Prop) [DecidablePred p]
    (hc : Reads u a z s b count n) (hb : n ≤ b)
    (ht : ∀ j < n, Reads u a (Γ := Γ.indexed) (z, j) s b test (if p j then 1 else 0))
    (hr : r ≤ n) (hit : r < n → p r) (before : ∀ j < r, ¬ p j) :
    Reads u a z s b (sentinel count test) r := by
  constructor
  · refine ⟨Nat.zero_le _, hc.ok, hc.eval.trans_le hb, fun j hj ↦ ?_⟩
    exact ⟨trivial, trivial, fun _ ↦ ⟨(ht j (hj.trans_eq hc.eval)).ok, Nat.zero_le _,
      fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩, fun _ ↦ trivial⟩
  refine (Expr.fold_eval (fun j ↦ min j r) (by simp; rfl) ?_).trans ?_
  · intro j hj
    change (if j ≤ min j r then
      (if test.eval u a (z, j) ≤ 0 then j+1 else j) else min j r) = min (j+1) r
    have lt := hj.trans_eq hc.eval
    rw [(ht j lt).eval]
    rcases lt_trichotomy j r with h | rfl | h
    · rw [ite_eq_right (before j h)]
      split_ifs <;> omega
    · simp [hit lt]
    split_ifs <;> omega
  rw [hc.eval, min_eq_right hr]

/-- Failure includes the empty scan. -/
theorem sentinel_miss (p : ℕ → Prop) [DecidablePred p]
    (hc : Reads u a z s b count n) (hb : n ≤ b)
    (ht : ∀ j < n, Reads u a (Γ := Γ.indexed) (z, j) s b test (if p j then 1 else 0))
    (miss : ∀ j < n, ¬ p j) :
    Reads u a z s b (sentinel count test) n :=
  sentinel_spec p hc hb ht le_rfl (fun h ↦ (lt_irrefl _ h).elim) miss

/-- The fallback needs no size bound and may itself be a matching index. -/
theorem first_nat (p : ℕ → Prop) [DecidablePred p]
    (hc : Reads u a z s b count n) (hb : n ≤ b)
    (hd : Reads u a z s b fallback d)
    (ht : ∀ j < n, Reads u a (Γ := Γ.indexed) (z, j) s b test (if p j then 1 else 0))
    (hr : r ≤ n) (hit : r < n → p r) (before : ∀ j < r, ¬ p j) :
    Reads u a z s b (first count fallback test) (if n ≤ r then d else r) := by
  have h := sentinel_spec p hc hb ht hr hit before
  refine ⟨⟨hc.ok, h.ok, fun _ ↦ hd.ok, fun _ ↦ h.ok⟩, ?_⟩
  change (if count.eval u a z ≤ (sentinel count test).eval u a z then fallback.eval u a z
    else (sentinel count test).eval u a z) = _
  rw [hc.eval, h.eval, hd.eval]

/-- Test a bounded universal statement, including the empty conjunction. -/
theorem all_nat (p : ℕ → Prop) [DecidablePred p]
    (hc : Reads u a z s b count n) (hb : n ≤ b) (one : 1 ≤ b)
    (ht : ∀ j < n, Reads u a (Γ := Γ.indexed) (z, j) s b test (if p j then 1 else 0)) :
    Reads u a z s b (all count test) (if ∀ j < n, p j then 1 else 0) := by
  have hn : ∀ j < n, Reads u a (Γ := Γ.indexed) (z, j) s b (indicator test (lit 0))
      (if ¬ p j then 1 else 0) := by
    intro j hj
    refine ⟨⟨(ht j hj).ok, Nat.zero_le _, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
    change (if test.eval u a (z, j) ≤ 0 then 1 else 0) = _
    rw [(ht j hj).eval]
    by_cases h : p j <;> simp [h]
  obtain ⟨i, hi, he⟩ : ∃ i, Reads u a z s b (sentinel count (indicator test (lit 0))) i ∧
      (n ≤ i ↔ ∀ j < n, p j) := by
    by_cases h : ∃ j, j < n ∧ ¬ p j
    · obtain ⟨lt, hp⟩ := Nat.find_spec h
      refine ⟨_, sentinel_spec (fun j ↦ ¬ p j) hc hb hn lt.le (fun _ ↦ hp)
        (fun j hj hj' ↦ Nat.find_min h hj ⟨hj.trans lt, hj'⟩), ?_⟩
      exact iff_of_false lt.not_ge (fun q ↦ hp (q _ lt))
    push Not at h
    exact ⟨n, sentinel_miss (fun j ↦ ¬ p j) hc hb hn (fun j hj hn' ↦ hn' (h j hj)),
      iff_of_true le_rfl h⟩
  refine ⟨⟨hc.ok, hi.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if count.eval u a z ≤ (sentinel count (indicator test (lit 0))).eval u a z
    then 1 else 0) = _
  simp only [hc.eval, hi.eval, he]

variable {α : Type} [ScanOrder α]
open ScanOrder (size)

private def atSlot (p : α → Prop) (j : ℕ) : Prop :=
  ∃ x, (ScanOrder.index x).val = j ∧ p x

private theorem atSlot_index (p : α → Prop) (x : α) :
    atSlot p (ScanOrder.index x).val ↔ p x := by
  refine ⟨?_, fun h ↦ ⟨x, rfl, h⟩⟩
  rintro ⟨y, e, hy⟩
  exact ScanOrder.index.injective (Fin.ext e) ▸ hy

private theorem read_slots (p : α → Prop) [DecidablePred p]
    (ht : ∀ x, Reads u a (Γ := Γ.indexed) (z, (ScanOrder.index x).val) s b test
      (if p x then 1 else 0)) :
    ∀ j < size (α := α), Reads u a (Γ := Γ.indexed) (z, j) s b test
      (if atSlot p j then 1 else 0) := by
  intro j hj
  have h := ht (ScanOrder.index.symm ⟨j, hj⟩)
  have e := atSlot_index p (ScanOrder.index.symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply] at h e
  simpa only [e] using h

/-- Without a fallback, an existing match returns the least successful slot. -/
theorem sentinel_pick {p : α → Prop} [DecidablePred p] (ex : ∃ x, p x)
    (hc : Reads u a z s b count (size (α := α))) (hb : size (α := α) ≤ b)
    (ht : ∀ y, Reads u a (Γ := Γ.indexed) (z, (ScanOrder.index y).val) s b test
      (if p y then 1 else 0)) :
    Reads u a z s b (sentinel count test) (ScanOrder.index (pick ex).val).val := by
  refine sentinel_spec _ hc hb (read_slots p ht) (ScanOrder.index (pick ex).val).isLt.le
    (fun _ ↦ ⟨_, rfl, (pick ex).property⟩) ?_
  rintro _ hj ⟨y, rfl, hy⟩
  exact hj.not_ge (pick_min ex hy)

/-- Realize the supplied scan order, keeping the caller's fallback on failure. -/
theorem first_spec (x : α) (p : α → Prop) [DecidablePred p]
    (hc : Reads u a z s b count (size (α := α)))
    (hb : size (α := α) ≤ b) (hd : Reads u a z s b fallback (ScanOrder.index x).val)
    (ht : ∀ y, Reads u a (Γ := Γ.indexed) (z, (ScanOrder.index y).val) s b test
      (if p y then 1 else 0)) :
    Reads u a z s b (first count fallback test)
      (ScanOrder.index (EnsembleScript.first x p)).val := by
  have h := read_slots p ht
  by_cases ex : ∃ y, p y
  · rw [EnsembleScript.first_pick x ex]
    have lt := (ScanOrder.index (pick ex).val).isLt
    have ans := first_nat _ hc hb hd h lt.le
      (fun _ ↦ ⟨_, rfl, (pick ex).property⟩) (by
        rintro _ hj ⟨y, rfl, hy⟩
        exact hj.not_ge (pick_min ex hy))
    rwa [ite_eq_right lt.not_ge] at ans
  rw [EnsembleScript.first_default x (not_exists.mp ex)]
  have ans := first_nat _ hc hb hd h le_rfl (fun lt ↦ (lt_irrefl _ lt).elim)
    (by rintro _ _ ⟨y, _, hy⟩; exact ex ⟨y, hy⟩)
  rwa [ite_eq_left le_rfl] at ans

/-- A universal test over the whole type needs only its scan order. -/
theorem all_spec (p : α → Prop) [DecidablePred p]
    (hc : Reads u a z s b count (size (α := α)))
    (hb : size (α := α) ≤ b) (one : 1 ≤ b)
    (ht : ∀ y, Reads u a (Γ := Γ.indexed) (z, (ScanOrder.index y).val) s b test
      (if p y then 1 else 0)) :
    Reads u a z s b (all count test) (if ∀ x, p x then 1 else 0) := by
  have e : (∀ j < size (α := α), atSlot p j) ↔ ∀ x, p x := by
    refine ⟨fun h x ↦ (atSlot_index p x).mp (h _ (ScanOrder.index x).isLt), ?_⟩
    intro h j hj
    exact ⟨ScanOrder.index.symm ⟨j, hj⟩, by simp, h _⟩
  simpa only [e] using all_nat _ hc hb one (read_slots p ht)

/-- Add an unrelated binder outside the test's index. -/
def inner {β : Type} [Bank β] (e : Expr Γ.indexed β) : Expr Γ.indexed.indexed β where
  eval u a v := e.eval u a (v.1.1, v.2)
  ok u a v := e.ok u a (v.1.1, v.2)
  extra := e.extra
  code p := e.code (p.1.1, p.2)
  spec r := e.spec ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩

/-- The inserted binder is invisible to the expression. -/
theorem inner_spec {β : Type} [Bank β] {e : Expr Γ.indexed β} {y : β} {j : ℕ}
    (h : Reads u a (Γ := Γ.indexed) (z, j) s b e y) (i : ℕ) :
    Reads u a (Γ := Γ.indexed.indexed) ((z, i), j) s b (inner e) y :=
  ⟨h.ok, h.eval⟩

end OnlineMetricMatching.PathAllocation.ArrayFirst
