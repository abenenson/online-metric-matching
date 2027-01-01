module

public import OnlineMetricMatching.PathAllocation.Service.Transport.TransportTrace

/-!
# From unit service to fractional service on original requests

Read Trace.Valid.batch_size, batch_inventory and batch_bound together.
The rounding input consists of the physical batch numerators and the
common denominator G * M. No divisibility of individual columns is needed.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.Transport
open Finset

variable {X : Type} [Fintype X]

variable {n M G : ℕ}

section Indexing

variable {α : Type}

def newest (n : ℕ) (u : ℕ → α) (i : Fin n) := u i.rev.val

theorem newest_push (u : ℕ → α) (n : ℕ) :
    newest (n + 1) u = push (u n) (newest n u) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [newest, push]
  | succ i => simp [newest, push, Fin.rev_succ]

theorem sum_newest [AddCommMonoid α] (n : ℕ) (u : ℕ → α) :
    ∑ i, newest n u i = ∑ i ∈ range n, u i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => u i.val)

theorem sum_blocks [AddCommMonoid α] (n M : ℕ) (f : ℕ → α) :
    ∑ t ∈ range (n * M), f t =
      ∑ i ∈ range n, ∑ j ∈ range M, f (i * M + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

def repeatUnits (M : ℕ) (u : ℕ → α) (t : ℕ) := u (t / M)

theorem repeat_at (u : ℕ → α) (i j : ℕ) (hj : j < M) :
    repeatUnits M u (i * M + j) = u i := by
  unfold repeatUnits
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < M), Nat.div_eq_of_lt hj, zero_add]

theorem repeat_sum [AddCommMonoid α] (u : ℕ → α) :
    ∑ t ∈ range (n * M), repeatUnits M u t = M • ∑ i ∈ range n, u i := by
  rw [sum_blocks, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _j ∈ range M, u i := sum_congr rfl fun j hj => repeat_at _ _ _ (mem_range.mp hj)
    _ = _ := by simp

omit [Fintype X] in
/-- A perfect comparison on the original requests uses exactly the scaled
capacity when each destination is repeated for the corresponding units. -/
theorem repeat_capacity [DecidableEq X] (y : ℕ → X) (cap : X → ℕ)
    (hc : ∀ z, ∑ i ∈ range n, (if y i = z then 1 else 0 : ℕ) = cap z) (z : X) :
    ∑ t ∈ range (n * M), (if repeatUnits M y t = z then 1 else 0 : ℕ) = M * cap z := by
  rw [← hc z, ← smul_eq_mul]
  exact repeat_sum (fun i => if y i = z then 1 else 0)

end Indexing

/-- Sum physical ticks, without rounding. -/
def batch (M : ℕ) (a : ℕ → X → ℕ) (i : ℕ) (y : X) := ∑ j ∈ range M, a (i * M + j) y

theorem batch_cost (d : X → X → ℝ) (G M n : ℕ) (x : ℕ → X) (a : ℕ → X → ℕ) :
    ∑ i ∈ range n, cost d (G*M) (x i) (batch M a i) =
      (∑ t ∈ range (n*M), cost d G (repeatUnits M x t) (a t)) / M := by
  rw [sum_blocks, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv]
  have he : ∑ j ∈ range M, cost d G (repeatUnits M x (i*M+j)) (a (i*M+j)) =
      ∑ j ∈ range M, cost d G (x i) (a (i*M+j)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [repeat_at _ _ _ (mem_range.mp hj)]
  rw [he]
  unfold cost value batch
  simp only [Nat.cast_sum, Nat.cast_mul, sum_mul, div_mul_eq_div_div]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

def ticks (G M : ℕ) (cap : X → ℕ) (y : X) := cap y * (G*M)

theorem ticks_total (cap : X → ℕ) (h : ∑ y, cap y = n) :
    ∑ y, ticks G M cap y = n*M*G := by
  unfold ticks
  rw [← sum_mul, h, mul_comm G, mul_assoc]

def fraction (den : ℕ) (v : X → ℕ) (y : X) : ℝ := (v y : ℝ) / den

omit [Fintype X] in
theorem fraction_nonneg (den : ℕ) (v : X → ℕ) (y : X) : 0 ≤ fraction den v y := by
  unfold fraction
  positivity

theorem fraction_cost (d : X → X → ℝ) (den : ℕ) (x : X) (v : X → ℕ) :
    ∑ y, fraction den v y * d x y = cost d den x v := by
  simp only [cost, value, fraction, div_eq_mul_inv, sum_mul, mul_right_comm _ (den : ℝ)⁻¹]

namespace Trace.Valid

variable [DecidableEq X] {r : Trace X} {cap : X → ℕ}
    (h : r.Valid G (n*M) (ticks G M cap))
include h

theorem batch_size (i : ℕ) (hi : i < n) : ∑ y, batch M r.physical i y = G*M := by
  unfold batch
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range M, G := by
      refine sum_congr rfl fun j hj => (h.step _ ?_).size
      exact (Nat.add_lt_add_left (mem_range.mp hj) (i*M)).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hi)
    _ = _ := by simp [mul_comm]

theorem batch_inventory (i : ℕ) (hi : i ≤ n) (y : X) :
    col (r.plan (i*M)) y + ∑ k ∈ range i, batch M r.physical k y = cap y * (G*M) := by
  have hs := h.inventory (i*M) (Nat.mul_le_mul_right M hi) y
  rw [sum_blocks] at hs
  exact hs

theorem batch_balance (i : ℕ) (hi : i < n) (y : X) :
    col (r.plan ((i+1)*M)) y + batch M r.physical i y = col (r.plan (i*M)) y := by
  have hs := h.batch_inventory (i+1) hi y
  rw [sum_range_succ] at hs
  have hp := h.batch_inventory i hi.le y
  omega

theorem batch_probability (hG : 0 < G) (hM : 0 < M) (i : ℕ) (hi : i < n) :
    ∑ y, fraction (G*M) (batch M r.physical i) y = 1 := by
  simp only [fraction, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, h.batch_size i hi]
  exact mul_inv_cancel₀ (by positivity : ((G*M : ℕ) : ℝ) ≠ 0)

theorem batch_capacity (hG : 0 < G) (hM : 0 < M) (i : ℕ) (hi : i ≤ n) (y : X) :
    fraction (G*M) (col (r.plan (i*M))) y +
        ∑ k ∈ range i, fraction (G*M) (batch M r.physical k) y = cap y := by
  simp only [fraction, div_eq_mul_inv, ← sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_add,
    h.batch_inventory i hi, Nat.cast_mul]
  rw [← div_eq_mul_inv, mul_div_cancel_right₀ _ (by positivity : (G : ℝ) * M ≠ 0)]

theorem batch_used_le (hG : 0 < G) (hM : 0 < M) (i : ℕ) (hi : i ≤ n) (y : X) :
    ∑ k ∈ range i, fraction (G*M) (batch M r.physical k) y ≤ cap y := by
  rw [← h.batch_capacity hG hM i hi y]
  exact le_add_of_nonneg_left (fraction_nonneg _ _ _)

/-- Original service cost, for a comparison whose per-request charges are
repeated over units. Error is still specified per unit. -/
theorem batch_bound {d : X → X → ℝ} {D : ℝ} (hd : Geometry d D)
    (hG : 0 < G) (hM : 0 < M) {x : ℕ → X} {err p pooled : ℕ → ℝ} (charge : ℕ → ℝ)
    (c : r.Comparison d G (n*M) (repeatUnits M x) err p pooled
      (∑ t ∈ range (n*M), repeatUnits M charge t)) :
    ∑ i ∈ range n, cost d (G*M) (x i) (batch M r.physical i) ≤
      2 * ∑ i ∈ range n, charge i +
        (2 * ∑ t ∈ range (n*M), err t + 3 * Fintype.card X * D) / M := by
  rw [batch_cost]
  have hs := h.total_cost hd hG c
  rw [repeat_sum, nsmul_eq_mul] at hs
  apply (div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ M)).trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < M), add_mul,
    div_mul_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)]
  exact le_of_eq (by ring)

end Trace.Valid


/-! ## A fixed online implementation of the transport layer -/

variable [DecidableEq X]

/-- Choose a largest row by one scan. The seed may be any leaf. -/
def select (js : List X) (seed : X) (T : Plan X) :=
  js.foldr (fun i j => if row T j ≤ row T i then i else j) seed

omit [DecidableEq X] in
theorem select_max (js : List X) (seed : X) (T : Plan X) (i : X) (hi : i ∈ js) :
    row T i ≤ row T (select js seed T) := by
  induction js with
  | nil => simp at hi
  | cons k ks ih =>
    change row T i ≤ row T (if row T (select ks seed T) ≤ row T k then k else select ks seed T)
    rcases List.mem_cons.mp hi with h | h
    · subst i
      split <;> omega
    · specialize ih h
      split <;> omega

theorem select_target {js : List X} (he : js.toFinset = univ) (seed : X)
    {T : Plan X} (hG : 0 < G) (ht : G ≤ ∑ i, row T i) : Target G T (select js seed T) := by
  have h (i : X) := select_max js seed T i (List.mem_toFinset.mp (he.symm ▸ mem_univ i))
  obtain ⟨b, hb⟩ := target_exists hG ht
  exact ⟨hb.1.trans_le (h b), fun i hi => hi.trans (h i)⟩

namespace Trace

/-- Only the pooled row vector is passed to the service game. Neither
the horizon nor the physical realization enters this call. -/
def online (G : ℕ) (q : X → ℕ) (js : List X) (seed : X)
    (game : ℕ → (X → ℕ) → X → ℕ) : Trace X :=
  run G q js (fun _ => select js seed) (fun t P => game t (row P))

variable {js : List X} {game game' : ℕ → (X → ℕ) → X → ℕ}

theorem online_valid (seed : X) (hn : js.Nodup) (he : js.toFinset = univ)
    (hG : 0 < G) {cap : X → ℕ} (hc : ∑ y, cap y = n)
    (legal : ∀ t, t < n*M → ∀ z : X → ℕ, (∃ i, 0 < z i) →
      (∀ i, 0 < z i → G ≤ z i) →
      (∑ i, game t z i) = G ∧ (∀ i, 0 < game t z i → 0 < z i)) :
    (online G (ticks G M cap) js seed game).Valid G (n*M) (ticks G M cap) := by
  apply run_valid js hn he _ _ (ticks_total cap hc).ge
  intro t ht T P hs
  have hb := select_target he seed hG hs
  have hp : ∃ i, 0 < row P i := by
    have hm : G ≤ ∑ i, row P i := by
      rw [marginal_total]
      rw [marginal_total] at hs
      simpa only [P, pool_col] using hs
    obtain ⟨i, hi⟩ := target_exists hG hm
    exact ⟨i, hi.1⟩
  obtain ⟨ha, hl⟩ := legal t ht (row P) hp (fun i hi => pool_floor hb hs i (mem_live.mpr hi))
  exact ⟨hb, ha, fun i hi => mem_live.mpr (hl i hi)⟩

/-- Changing later game calls cannot alter either the plan or any
physical withdrawal in an already processed prefix. -/
theorem online_prefix (G : ℕ) (q : X → ℕ) (js : List X) (seed : X)
    (h : ∀ t, t < n → game t = game' t) :
    let r := online G q js seed game
    let s := online G q js seed game'
    r.plan n = s.plan n ∧ ∀ t, t < n → r.physical t = s.physical t := by
  let pick := fun _ : ℕ => select js seed
  let T (g : ℕ → (X → ℕ) → X → ℕ) := states G q js pick (fun t P => g t (row P))
  have same (t : ℕ) (ht : t ≤ n) : T game t = T game' t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      specialize ih (by omega)
      unfold T at ih ⊢
      rw [states, states, ih, h t ht]
  refine ⟨same n le_rfl, fun t ht => ?_⟩
  have hs := same t ht.le
  unfold T pick at hs
  simp only [physical, online, run, hs, h t ht]

end Trace

end OnlineMetricMatching.PathAllocation.Transport
