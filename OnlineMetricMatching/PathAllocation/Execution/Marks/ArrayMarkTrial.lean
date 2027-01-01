module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprSums
public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarksScan

/-!
# First successful spending cut in a local array

`chosen` evaluates the successive trial masses against a single snapshot of the rows.
The outer fold visits cuts from zero through the current time. Its inner sum reads
only earlier rows. `chosen_eval` identifies the result with the minimum in
`MarkScan.takeRows`, and `mem_takeRows` describes the rows to spend.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.ArrayMarkTrial

open LocalArrays Finset

/-- The current row and the two thresholds live in the original scope. The last
three operands see the candidate row through `Expr.idx`. The near flag already
includes the comparison with the radius `r`. -/
structure Operands (Γ : Scope) where
  t : Expr Γ ℕ
  r : Expr Γ ℝ
  d : Expr Γ ℝ
  current : Expr Γ ℝ
  spent : Expr Γ.indexed ℕ
  near : Expr Γ.indexed ℕ
  cost : Expr Γ.indexed ℝ

variable {Γ : Scope} (e : Operands Γ) {u : Input} {m : Mem} {v : Γ.Val} {s b : ℕ}

/-- A positive cost strictly below the threshold. -/
def small (c d : Expr Γ ℝ) : Expr Γ ℕ :=
  .ifLE c (.cast (.lit 0)) (.lit 0) (.ifLE d c (.lit 0) (.lit 1))

/-- Test availability in the original snapshot. -/
def available : Expr Γ.indexed ℕ :=
  .ifLE (.lit 1) e.spent (.lit 0)
    (.ifLE (.lit 1) e.near (small e.cost e.d.outer) (.lit 0))

/-- Ignore the enclosing cut and its accumulator while reading an earlier row. -/
def inCut (term : Expr Γ.indexed ℝ) : Expr (Γ.push ℕ).indexed ℝ where
  eval u m w := term.eval u m (w.1.1, w.2)
  ok u m w := term.ok u m (w.1.1, w.2)
  extra := term.extra
  code p := term.code (p.1.1, p.2)
  spec h := term.spec ⟨h.le, h.base, h.locals.1.1, h.locals.2⟩

/-- Mass at cut `p` in the fold scope `(v, p, previous)`. -/
def trialMass : Expr (Γ.push ℕ) ℝ :=
  e.current.lift ℕ + (Expr.index ℕ).sum
    (inCut (.ifLE (.lit 1) (available e) e.cost (.cast (.lit 0))))

/-- At cut `p`, an accumulator below `p` already holds the answer. Otherwise
test the mass and keep `p` on success or move on to `p+1` on failure. -/
def step : Expr (Γ.push ℕ) ℕ :=
  .ifLE (.index ℕ) (.acc ℕ)
    (.ifLE (e.d.lift ℕ) (trialMass e) (.index ℕ) (.succ (.index ℕ))) (.acc ℕ)

/-- Least successful cut, with sentinel `t+1` for a failed scan or ineligible arrival. -/
def chosen : Expr Γ ℕ :=
  .ifLE (.lit 1) (small e.current e.d) (e.t.succ.fold (.lit 0) (step e)) e.t.succ

/-- Safety of the inputs at a fixed snapshot. No row operand is needed at or after `t`. -/
structure Safe (u : Input) (m : Mem) (v : Γ.Val) (s b : ℕ) : Prop where
  bound : e.t.eval u m v + 2 ≤ b
  time : e.t.ok u m v s b
  radius : e.r.ok u m v s b
  threshold : e.d.ok u m v s b
  current : e.current.ok u m v s b
  rows : ∀ j < e.t.eval u m v, e.spent.ok u m (v, j) s b ∧
    e.near.ok u m (v, j) s b ∧ e.cost.ok u m (v, j) s b

variable {X : Type} [MetricSpace X] {x : ℕ → X} {a : ℕ → ℝ} {r d : ℝ}
  {used : Finset ℕ} {t : ℕ}

/-- Values at a single arrival. Both flags are one for true and zero for false. -/
structure Models (u : Input) (m : Mem) (v : Γ.Val) (x : ℕ → X) (a : ℕ → ℝ)
    (r d : ℝ) (used : Finset ℕ) (t : ℕ) : Prop where
  time : e.t.eval u m v = t
  radius : e.r.eval u m v = r
  threshold : e.d.eval u m v = d
  current : e.current.eval u m v = a t
  spent : ∀ j < t, e.spent.eval u m (v, j) = if j ∈ used then 1 else 0
  near : ∀ j < t, e.near.eval u m (v, j) = if dist (x j) (x t) ≤ r then 1 else 0
  cost : ∀ j < t, e.cost.eval u m (v, j) = a j

private theorem small_ok {c d : Expr Γ ℝ} (hc : c.ok u m v s b)
    (hd : d.ok u m v s b) (one : 1 ≤ b) : (small c d).ok u m v s b :=
  ⟨hc, ⟨Nat.zero_le _, trivial⟩, fun _ ↦ Nat.zero_le _,
    fun _ ↦ ⟨hd, hc, fun _ ↦ Nat.zero_le _, fun _ ↦ one⟩⟩

/-- The availability bit needs only the comparison operands for this row. -/
theorem available_ok (h : Safe e u m v s b) {j : ℕ} (hj : j < e.t.eval u m v) :
    (available e).ok u m (v, j) s b := by
  obtain ⟨hs, hn, hc⟩ := h.rows j hj
  have one : 1 ≤ b := le_trans (by omega) h.bound
  exact ⟨one, hs, fun _ ↦ Nat.zero_le _, fun _ ↦
    ⟨one, hn, fun _ ↦ small_ok hc h.threshold one, fun _ ↦ Nat.zero_le _⟩⟩

/-- At the last cut, the sum still stops before the arriving row. -/
theorem trialMass_ok (h : Safe e u m v s b) {p : ℕ} (hp : p ≤ e.t.eval u m v)
    (q : ℕ) : (trialMass e).ok u m (v, p, q) s b := by
  have len := h.bound
  refine ⟨h.current, ⟨trivial, show p ≤ b by omega, ?_⟩, by intro eq; cases eq⟩
  intro j hj
  have lt := lt_of_lt_of_le (show j < p from hj) hp
  exact ⟨show 1 ≤ b by omega, available_ok e h lt, fun _ ↦ (h.rows j lt).2.2,
    fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩

/-- Safety of the guarded fold. This does not require the row flags to be correct. -/
theorem chosen_ok (h : Safe e u m v s b) : (chosen e).ok u m v s b := by
  have len := h.bound
  have one : 1 ≤ b := by omega
  refine ⟨one, small_ok h.current h.threshold one, fun _ ↦ ?_, fun _ ↦ ⟨h.time, trivial⟩⟩
  refine ⟨Nat.zero_le _, ⟨h.time, trivial⟩, show e.t.eval u m v + 1 ≤ b by omega, ?_⟩
  intro p hp
  have le := Nat.le_of_lt_succ (show p < e.t.eval u m v + 1 from hp)
  exact ⟨trivial, trivial, fun _ ↦
    ⟨h.threshold, trialMass_ok e h le _, fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩,
    fun _ ↦ trivial⟩

private theorem small_eval (c d : Expr Γ ℝ) :
    (small c d).eval u m v = if 0 < c.eval u m v ∧ c.eval u m v < d.eval u m v
      then 1 else 0 := by
  change (if c.eval u m v ≤ (↑(0 : ℕ) : ℝ) then (0 : ℕ)
    else if d.eval u m v ≤ c.eval u m v then 0 else 1) = _
  rw [Nat.cast_zero]
  split_ifs <;> grind

variable (h : Models e u m v x a r d used t)
include h

/-- Exact bit in the original snapshot, with both inequalities on the cost strict. -/
theorem available_eval {j : ℕ} (hj : j < t) :
    (available e).eval u m (v, j) =
      if j ∉ used ∧ 0 < a j ∧ a j < d ∧ dist (x j) (x t) ≤ r then 1 else 0 := by
  change (if 1 ≤ e.spent.eval u m (v, j) then 0 else if 1 ≤ e.near.eval u m (v, j)
    then (small e.cost e.d.outer).eval u m (v, j) else 0) = _
  rw [h.spent j hj, h.near j hj, small_eval (v := (v, j)) e.cost e.d.outer, h.cost j hj]
  have hd : e.d.outer.eval u m (v, j) = d := h.threshold
  rw [hd]
  grind

/-- Each mass test includes the arriving row exactly once. -/
theorem trialMass_eval {p : ℕ} (hp : p ≤ t) (q : ℕ) :
    (trialMass e).eval u m (v, p, q) = ∑ j ∈ MarkScan.trial x a r d used t p, a j := by
  change e.current.eval u m v + (∑ j ∈ range p, if 1 ≤ (available e).eval u m (v, j)
    then e.cost.eval u m (v, j) else (↑(0 : ℕ) : ℝ)) = _
  rw [h.current, MarkScan.trial, sum_insert, sum_filter]
  · congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have lt := lt_of_lt_of_le (mem_range.mp hj) hp
    rw [available_eval e h lt, h.cost j lt, Nat.cast_zero]
    split <;> simp
  · exact fun ht ↦ hp.not_gt (mem_range.mp (mem_filter.mp ht).1)

private theorem scan_eval {q : ℕ} (bound : q ≤ t + 1)
    (least : ∀ p ∈ MarkScan.cuts x a r d used t, q ≤ p)
    (hit : q ≤ t → q ∈ MarkScan.cuts x a r d used t) :
    (e.t.succ.fold (.lit 0) (step e)).eval u m v = q := by
  have count : e.t.succ.eval u m v = t + 1 := congrArg Nat.succ h.time
  refine (Expr.fold_eval (fun p ↦ min p q) (Nat.zero_min q).symm ?_).trans
    (min_eq_right (count.symm ▸ bound))
  intro p hp
  rw [count] at hp
  change (if p ≤ min p q then
    (if e.d.eval u m v ≤ (trialMass e).eval u m (v, p, min p q) then p else p + 1)
    else min p q) = min (p + 1) q
  rw [h.threshold, trialMass_eval e h (Nat.le_of_lt_succ hp)]
  have test : (d ≤ ∑ j ∈ MarkScan.trial x a r d used t p, a j) ↔
      p ∈ MarkScan.cuts x a r d used t := by
    simp [MarkScan.cuts, hp]
  by_cases success : p ∈ MarkScan.cuts x a r d used t
  · rw [ite_eq_left (test.mpr success)]
    have := least p success
    split <;> omega
  rw [ite_eq_right (mt test.mp success)]
  have ne : p ≠ q := by
    rintro rfl
    exact success (hit (Nat.le_of_lt_succ hp))
  split <;> omega

/-- The fold returns the least successful cut on a small positive arrival, and
the sentinel otherwise. Distances can vary arbitrarily with the row index. -/
theorem chosen_eval :
    (chosen e).eval u m v =
      if c : (0 < a t ∧ a t < d) ∧ (MarkScan.cuts x a r d used t).Nonempty then
        (MarkScan.cuts x a r d used t).min' c.2
      else t + 1 := by
  change (if 1 ≤ (small e.current e.d).eval u m v then
    (e.t.succ.fold (.lit 0) (step e)).eval u m v else e.t.eval u m v + 1) = _
  rw [small_eval, h.current, h.threshold, h.time]
  by_cases good : 0 < a t ∧ a t < d
  · rw [ite_eq_left good, ite_eq_left le_rfl]
    split
    · rename_i c
      have hit := min'_mem _ c.2
      exact scan_eval e h (mem_range.mp (mem_filter.mp hit).1).le (min'_le _) (fun _ ↦ hit)
    · rename_i c
      have empty : ∀ p, p ∉ MarkScan.cuts x a r d used t :=
        fun p hp ↦ c ⟨good, p, hp⟩
      exact scan_eval e h le_rfl (fun p hp ↦ (empty p hp).elim) (by intro; omega)
  simp [good]

/-- The sentinel bounds every output, including when the cut set is empty. -/
theorem chosen_le : (chosen e).eval u m v ≤ t + 1 := by
  rw [chosen_eval e h]
  split
  · rename_i c
    exact (mem_range.mp (mem_filter.mp (min'_mem _ c.2)).1).le
  exact le_rfl

/-- Spend the current row and exactly the available rows before the cut on success.
The earlier-row test is guarded by `j < chosen ≤ t`. -/
theorem mem_takeRows (j : ℕ) :
    j ∈ MarkScan.takeRows x a r d used t ↔ (chosen e).eval u m v ≤ t ∧
      (j = t ∨ j < (chosen e).eval u m v ∧ (available e).eval u m (v, j) = 1) := by
  rw [chosen_eval e h, MarkScan.takeRows]
  split
  · rename_i c
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem _ c.2)).1)
    rw [and_iff_right le, MarkScan.trial, mem_insert, mem_filter, mem_range]
    refine or_congr Iff.rfl (and_congr_right fun hj ↦ ?_)
    rw [available_eval e h (hj.trans_le le)]
    simp
  simp

/-- The arrival is spent exactly when the output is a valid cut. -/
theorem mem_takeRows_self :
    t ∈ MarkScan.takeRows x a r d used t ↔ (chosen e).eval u m v ≤ t := by
  simp [mem_takeRows e h]

/-- Spending an earlier row uses the availability bit from before this trial. -/
theorem mem_takeRows_earlier {j : ℕ} (hj : j < t) :
    j ∈ MarkScan.takeRows x a r d used t ↔ (chosen e).eval u m v ≤ t ∧
      j < (chosen e).eval u m v ∧ (available e).eval u m (v, j) = 1 := by
  simp [mem_takeRows e h, hj.ne]

end OnlineMetricMatching.PathAllocation.ArrayMarkTrial
