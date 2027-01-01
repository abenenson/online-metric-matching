module

public import OnlineMetricMatching.PathAllocation.Rounding.MarkedEnsemble
public import OnlineMetricMatching.PathAllocation.Service.Transport.Transport

/-!
# From a causal game to irrevocable label assignments

A game sees original rows in chronological order, up to and including
the one being served. The transport trace executes M unit moves per row.
The marked policy reads exactly the corresponding physical batches in
newest-first order. No default mark or restriction on the marks is needed.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation
open Finset Transport

/-- The response on any pooled inventory with at least one live site
spends G ticks on live sites. The history includes the current request. -/
structure BatchedGame (X Y : Type) [Fintype X] (G M : ℕ) where
  hG : 0 < G
  hM : 0 < M
  play : ∀ t : ℕ, (Fin (t / M + 1) → Y) → (X → ℕ) → X → ℕ
  legal : ∀ t y (z : X → ℕ), (∃ i, 0 < z i) → (∀ i, 0 < z i → G ≤ z i) →
    (∑ i, play t y z i) = G ∧ ∀ i, 0 < play t y z i → 0 < z i

namespace BatchedGame

variable {X Y L : Type} {G M n : ℕ}

/-- Read a newest-first tuple chronologically, continuing with a constant. -/
def pad (x : Fin n → Y) (a : Y) (i : ℕ) : Y :=
  if h : i < n then x (Fin.rev ⟨i, h⟩) else a

theorem newest_pad (x : Fin n → Y) (a : Y) : newest n (pad x a) = x := by
  funext i
  rw [newest, pad, dite_eq_left i.rev.isLt]
  exact congrArg x (Fin.rev_rev i)

theorem pad_newest (u : ℕ → Y) (a : Y) {i : ℕ} (hi : i < n) :
    pad (newest n u) a i = u i := by
  simp [pad, hi, newest]

variable [Fintype X] [DecidableEq X] [Fintype L]

/-- Number of copies at each physical site. -/
def capacity (v : L → X) (z : X) : ℕ := ∑ l, if z = v l then 1 else 0

theorem capacity_total (v : L → X) : ∑ z, capacity v z = Fintype.card L := by
  unfold capacity
  rw [sum_comm]
  simp

omit [Fintype X] in
theorem capacity_cast (v : L → X) (z : X) : (capacity v z : ℤ) = inventory v z := by
  unfold capacity inventory unitAt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases e : z = v l <;> simp [e]

variable [Nonempty X] [ScanOrder X]

/-- Use the first slot as the initial candidate in the largest-row scan. -/
def seed (X : Type) [Fintype X] [Nonempty X] [ScanOrder X] : X :=
  ScanOrder.index.symm ⟨0, by rw [ScanOrder.size_eq_card]; exact Fintype.card_pos⟩

variable (g : BatchedGame X Y G M) (v : L → X)

/-- One deterministic trace, independently of the sampled ensemble row. -/
def trace (u : ℕ → Y) : Trace X :=
  Trace.online G (ticks G M (capacity v)) (ScanOrder.slots X) (seed X)
    (fun t ↦ g.play t (fun i ↦ u i.val))

theorem trace_valid (u : ℕ → Y) :
    (g.trace v u).Valid G (Fintype.card L * M) (ticks G M (capacity v)) := by
  apply Trace.online_valid _ _ _ g.hG (capacity_total v)
  · exact fun t _ ↦ g.legal t _
  · exact List.nodup_ofFn_ofInjective ScanOrder.index.symm.injective
  · ext x
    simp only [List.mem_toFinset, ScanOrder.slots, List.mem_ofFn, mem_univ, iff_true]
    exact ⟨ScanOrder.index x, ScanOrder.index.symm_apply_apply _⟩

/-- A change in padding cannot affect any of the first n batches or
the plan after their last unit. -/
theorem trace_prefix {u w : ℕ → Y} (e : ∀ i, i < n → u i = w i) :
    (g.trace v u).plan (n*M) = (g.trace v w).plan (n*M) ∧
      ∀ i, i < n → batch M (g.trace v u).physical i = batch M (g.trace v w).physical i := by
  have same (t : ℕ) (ht : t < n*M) :
      g.play t (fun i ↦ u i.val) = g.play t (fun i ↦ w i.val) := by
    have lt := (Nat.div_lt_iff_lt_mul g.hM).mpr ht
    exact congrArg (g.play t) (funext fun i ↦ e i.val (lt_of_le_of_lt
      (Nat.le_of_lt_succ i.isLt) lt))
  obtain ⟨plan, phys⟩ := Trace.online_prefix G (ticks G M (capacity v))
    (ScanOrder.slots X) (seed X)
    (game := fun t ↦ g.play t (fun i ↦ u i.val))
    (game' := fun t ↦ g.play t (fun i ↦ w i.val)) same
  refine ⟨plan, fun i hi ↦ ?_⟩
  funext z
  refine sum_congr rfl fun j hj ↦ congrFun (phys (i*M+j) ?_) z
  exact (Nat.add_lt_add_left (mem_range.mp hj) (i*M)).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hi)

/-- Read the next batch using the new row for the constant continuation. -/
def service (x : Fin n → Y) (a : Y) : X → ℕ :=
  batch M (g.trace v (pad x a)).physical n

/-- Physical inventory after a prefix. The empty history needs no element of Y. -/
def remaining (x : Fin n → Y) : X → ℕ :=
  if h : 0 < n then col ((g.trace v (pad x (x ⟨0,h⟩))).plan (n*M))
  else ticks G M (capacity v)

theorem remaining_newest (u : ℕ → Y) (n : ℕ) :
    g.remaining v (newest n u) = col ((g.trace v u).plan (n*M)) := by
  unfold remaining
  split
  · exact congrArg col (g.trace_prefix v (fun _ hi ↦ pad_newest u _ hi)).1
  · have hn : n = 0 := by omega
    rw [hn, zero_mul, (g.trace_valid v u).initial, diagonal_col]

theorem service_newest (u : ℕ → Y) (n : ℕ) :
    g.service v (newest n u) (u n) = batch M (g.trace v u).physical n := by
  apply (g.trace_prefix v (n := n+1) (u := pad (newest n u) (u n)) (w := u) ?_).2 n
    (Nat.lt_succ_self n)
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact pad_newest _ _ lt
  · simp [pad]

theorem balance (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) (z : X) :
    g.remaining v (push a x) z + g.service v x a z = g.remaining v x z := by
  have e := (g.trace_valid v (pad x a)).batch_balance n h z
  rw [← g.remaining_newest, ← g.remaining_newest, newest_push, newest_pad,
    show pad x a n = a by simp [pad]] at e
  exact e

theorem total (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) :
    ∑ z, g.service v x a z = G*M :=
  (g.trace_valid v (pad x a)).batch_size n h

/-- The controller works on every marked history, including histories
outside any range of marks required for cost comparisons. -/
def policy (loc : Y → X) : MarkedPolicy v (G*M) loc :=
  MarkedPolicy.ofRemaining v _ loc (Nat.mul_pos g.hG g.hM)
    (fun x ↦ g.service v x) (fun x ↦ g.remaining v x)
    (fun _ z ↦ by simp [remaining, ticks, capacity_cast, mul_comm])
    (fun x a h ↦ g.balance v x a h) (fun x a h ↦ g.total v x a h)

variable (loc : Y → X)

/-- Every entry of the newest-first tick tuple comes from the same trace. -/
theorem ticks_newest (u : ℕ → Y) (n : ℕ) :
    (g.policy v loc).ticks (newest n u) = newest n (batch M (g.trace v u).physical) := by
  induction n with
  | zero => exact funext fun i ↦ i.elim0
  | succ n ih =>
    rw [newest_push, newest_push, MarkedPolicy.ticks_push, ih]
    exact congrArg (fun b ↦ push b (newest n (batch M (g.trace v u).physical)))
      (g.service_newest v u n)

variable [MetricSpace X]

/-- The normalized bill is exactly the physical batch cost on this prefix.
This identity is independent of the proof used to bound that cost. -/
theorem bill_div (u : ℕ → Y) (n : ℕ) :
    (g.policy v loc).bill (newest n u) / (G*M : ℕ) =
      ∑ i ∈ range n, Transport.cost dist (G*M) (loc (u i))
        (batch M (g.trace v u).physical i) := by
  rw [MarkedPolicy.bill, g.ticks_newest, div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  exact sum_newest n (fun i ↦ Transport.cost dist (G*M) (loc (u i))
    (batch M (g.trace v u).physical i))

variable [DecidableEq L] [ScanOrder L] (H : Levels X)

/-- Draw one uniform ensemble row before any marked requests arrive. -/
def lottery : Algorithm Y L where
  Coin := Fin (G*M)
  prob _ := ((G*M : ℕ) : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.mul_pos g.hG g.hM).ne')
  draw := (g.policy v loc).row H

/-- Expansion for folding the uniform row draw into other finite lotteries. -/
theorem lottery_mean (f : Rule Y L → ℝ) :
    (g.lottery v loc H).mean f =
      ∑ i, ((G*M : ℕ) : ℝ)⁻¹ * f ((g.policy v loc).row H i) := rfl

/-- Uniform label cost through any feasible prefix, for any marks. -/
theorem expected_cost (u : ℕ → Y) (hn : n ≤ Fintype.card L) :
    (g.lottery v loc H).mean (fun r ↦ OnlineMetricMatching.cost v (loc ∘ newest n u)
      (r.run (newest n u) hn)) ≤
    9 * ∑ i ∈ range n, Transport.cost dist (G*M) (loc (u i))
      (batch M (g.trace v u).physical i) := by
  rw [← g.bill_div v loc u n]
  exact (g.policy v loc).expected_cost H _ hn

/-- For a full input, any transport comparison for this trace bounds
the expected cost. Charges are per original row and errors per unit. -/
theorem expected_cost_of_comparison (u : ℕ → Y) {D : ℝ} (hd : Geometry (X := X) dist D)
    {err p pooled : ℕ → ℝ} (charge : ℕ → ℝ)
    (c : (g.trace v u).Comparison dist G (Fintype.card L*M) (repeatUnits M (loc ∘ u))
      err p pooled (∑ t ∈ range (Fintype.card L*M), repeatUnits M charge t)) :
    (g.lottery v loc H).mean (fun r ↦ OnlineMetricMatching.cost v
      (loc ∘ newest (Fintype.card L) u) (r.run (newest (Fintype.card L) u) le_rfl)) ≤
    9 * (2 * ∑ i ∈ range (Fintype.card L), charge i +
      (2 * ∑ t ∈ range (Fintype.card L*M), err t + 3 * Fintype.card X * D) / M) := by
  exact (g.expected_cost v loc H u le_rfl).trans (mul_le_mul_of_nonneg_left
    ((g.trace_valid v u).batch_bound hd g.hG g.hM charge c) (by norm_num))

end BatchedGame
end OnlineMetricMatching.PathAllocation
