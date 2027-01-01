module

public import OnlineMetricMatching.PathAllocation.Service.Transport.TransportStep

/-!
# An online trace and its three cumulative inequalities

Only times below N matter. State t precedes service t. The potential after
the final unit may retain its pre-shrink support.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.Transport
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

structure Trace (X : Type) where
  plan : ℕ → Plan X
  target : ℕ → X
  service : ℕ → X → ℕ
  used : ℕ → Plan X

namespace Trace

def physical (r : Trace X) (t : ℕ) : X → ℕ := col (r.used t)

structure Valid (r : Trace X) (G N : ℕ) (q : X → ℕ) : Prop where
  initial : r.plan 0 = diagonal q
  step : ∀ t, t < N →
    Step G (r.plan t) (r.target t) (r.service t) (r.used t) (r.plan (t + 1))

/-- Given a target selector and a service rule on pooled plans, iterate the
local withdrawal. The state at t never refers to a later request. -/
def states (G : ℕ) (q : X → ℕ) (js : List X) (pick : ℕ → Plan X → X)
    (serve : ℕ → Plan X → X → ℕ) : ℕ → Plan X
  | 0 => diagonal q
  | t + 1 =>
    let T := states G q js pick serve t
    let P := pool G T (pick t T)
    P - spend js P (serve t P)

def run (G : ℕ) (q : X → ℕ) (js : List X) (pick : ℕ → Plan X → X)
    (serve : ℕ → Plan X → X → ℕ) : Trace X :=
  let T := states G q js pick serve
  let b t := pick t (T t)
  let P t := pool G (T t) (b t)
  ⟨T, b, fun t => serve t (P t), fun t => spend js (P t) (serve t (P t))⟩

variable {G N : ℕ} {q : X → ℕ} {r : Trace X} {d : X → X → ℝ} {D : ℝ}

theorem Valid.stock (h : r.Valid G N q) (t : ℕ) (ht : t ≤ N) :
    (∑ j, col (r.plan t) j) + t * G = ∑ j, q j := by
  induction t with
  | zero => simp [h.initial]
  | succ t ih =>
    rw [Nat.succ_mul, add_comm (t * G), ← add_assoc, (h.step t ht).remaining]
    exact ih (by omega)

/-- The selector and service need only be legal on the actual current state
when at least one unit remains. The horizon is used only in this proof. -/
theorem run_valid (js : List X) (hn : js.Nodup) (he : js.toFinset = univ)
    (pick : ℕ → Plan X → X) (serve : ℕ → Plan X → X → ℕ)
    (hq : N * G ≤ ∑ j, q j)
    (legal : ∀ t, t < N →
      let T := states G q js pick serve t
      let P := pool G T (pick t T)
      G ≤ ∑ i, row T i →
      Target G T (pick t T) ∧ (∑ i, serve t P i) = G ∧
        ∀ i, 0 < serve t P i → i ∈ live P) :
    (run G q js pick serve).Valid G N q := by
  induction N with
  | zero => exact ⟨rfl, fun t ht => (Nat.not_lt_zero t ht).elim⟩
  | succ N ih =>
    rw [Nat.succ_mul] at hq
    have prev := ih (by omega) (fun t ht => legal t (by omega))
    refine ⟨prev.initial, fun t ht => ?_⟩
    by_cases h : t < N
    · exact prev.step t h
    have et : t = N := by omega
    subst t
    have hh : G ≤ ∑ i, row (states G q js pick serve N) i := by
      rw [marginal_total]
      have hs := prev.stock N le_rfl
      change (∑ j, col (states G q js pick serve N) j) + N * G = _ at hs
      omega
    obtain ⟨hb, ha, hs⟩ := legal N ht hh
    exact step_of_service js hn he hh hb ha hs

theorem Valid.inventory (h : r.Valid G N q) (t : ℕ) (ht : t ≤ N) (j : X) :
    col (r.plan t) j + ∑ u ∈ range t, r.physical u j = q j := by
  induction t with
  | zero => simp [h.initial]
  | succ t ih =>
    rw [sum_range_succ, add_comm _ (r.physical t j), ← add_assoc,
      physical, (h.step t ht).physical]
    exact ih (by omega)

/-- The optimization interface. At pooling use a maximizing leaf price f.
The common term c is the reward less past charges for the same feasible
data, with support restricted to the pooled support. The old objective
dominates that test by monotonicity. The next potential includes any
post-service shrink, so the transition also allows the final unshrunk value. -/
structure Comparison (r : Trace X) (d : X → X → ℝ) (G N : ℕ)
    (x : ℕ → X) (err p pooled : ℕ → ℝ) (charges : ℝ) : Prop where
  start : p 0 ≤ 0
  finish : -charges ≤ p N
  test : ∀ t, t < N → ∃ (f : X → ℝ) (c : ℝ),
    (∀ i j, f i - f j ≤ d i j) ∧
    pooled t = c - value G (row (pool G (r.plan t) (r.target t))) f ∧
    c - value G (row (r.plan t)) f ≤ p t
  transition : ∀ t, t < N →
    cost d G (x t) (r.service t) / 2 + p (t + 1) ≤ pooled t + err t

def moves (r : Trace X) (d : X → X → ℝ) (G t : ℕ) :=
  movement d G (r.plan t) (r.target t)

variable {x : ℕ → X} {err p pooled : ℕ → ℝ} {charges : ℝ}

theorem Comparison.virtual (c : r.Comparison d G N x err p pooled charges) :
    (∑ t ∈ range N, cost d G (x t) (r.service t)) / 2 ≤
      charges + ∑ t ∈ range N, err t + ∑ t ∈ range N, r.moves d G t := by
  have step (t : ℕ) (ht : t ∈ range N) :
      cost d G (x t) (r.service t) * (2 : ℝ)⁻¹ ≤
        (p t - p (t+1)) + err t + r.moves d G t := by
    obtain ⟨f, _, hf, he, hl⟩ := c.test t (mem_range.mp ht)
    unfold moves
    linarith only [he, hl, c.transition t (mem_range.mp ht),
      price_change (T := r.plan t) (b := r.target t) (G := G) f hf]
  have h := sum_le_sum step
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_range_sub'] at h
  linarith only [h, c.start, c.finish]

namespace Valid

variable (h : r.Valid G N q)
include h

theorem movement_bound (hd : Geometry d D) (hG : 0 < G) :
    ∑ t ∈ range N, r.moves d G t ≤ (Fintype.card X : ℝ) * D := by
  let budget (t : ℕ) := ((live (r.plan t)).card : ℝ) * D
  calc
    _ ≤ ∑ t ∈ range N, (budget t - budget (t+1)) :=
      sum_le_sum fun t ht => (h.step t (mem_range.mp ht)).loss hd hG
    _ = budget 0 - budget N := sum_range_sub' _ _
    _ ≤ budget 0 := sub_le_self _ (mul_nonneg (by positivity) hd.diameter)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ (live (r.plan 0))) hd.diameter

theorem transport_bound (hd : Geometry d D) (x : ℕ → X) :
    ∑ t ∈ range N, cost d G (x t) (r.physical t) ≤
      ∑ t ∈ range N, cost d G (x t) (r.service t) + ∑ t ∈ range N, r.moves d G t := by
  let F (t : ℕ) := freight d G (r.plan t)
  have step (t : ℕ) (ht : t ∈ range N) :
      cost d G (x t) (r.physical t) ≤
        cost d G (x t) (r.service t) + r.moves d G t + (F t - F (t+1)) := by
    unfold F physical moves
    linarith only [(h.step t (mem_range.mp ht)).amortized hd (x t)]
  have hs := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub'] at hs
  have hz : F 0 = 0 := by simp [F, h.initial, diagonal_free hd]
  have hp : 0 ≤ F N := freight_nonneg hd _ _
  linarith only [hs, hz, hp]

theorem total_cost (hd : Geometry d D) (hG : 0 < G)
    (c : r.Comparison d G N x err p pooled charges) :
    ∑ t ∈ range N, cost d G (x t) (r.physical t) ≤
      2 * (charges + ∑ t ∈ range N, err t) + 3 * Fintype.card X * D := by
  linarith only [c.virtual, h.movement_bound hd hG, h.transport_bound hd x]

end Valid
end Trace

end OnlineMetricMatching.PathAllocation.Transport
