module

public import OnlineMetricMatching.DistanceReduction.ReplayPermutation
public import OnlineMetricMatching.DistanceReduction.NearestServer
public import Mathlib.Data.Int.Log

/-!
# Dyadic phases and replay

The phase of an arrival includes that arrival in its offline prefix optimum.
A replay is required to agree with its past only within a phase. The live
permutation turns it into a rule that agrees with its past everywhere. The amortization
argument compares the resulting rule with its simulations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Finset Function

/-- Round a positive cost up to a power of two, reserving zero for free prefixes. -/
def budget (p : ℝ) : ℝ := if 0 < p then 2 ^ Int.clog 2 p else 0

theorem le_budget (p : ℝ) : p ≤ budget p := by
  unfold budget
  split
  · simpa using Int.self_le_zpow_clog (by decide : 1 < 2) p
  · exact le_of_not_gt ‹_›

theorem budget_lt {p : ℝ} (h : 0 < p) : budget p < 2 * p := by
  rw [budget, ite_eq_left h]
  have t := Int.zpow_pred_clog_lt_self (by decide : 1 < 2) h
  rw [Nat.cast_ofNat, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_lt_iff₀
    (by norm_num : (0 : ℝ) < 2)] at t
  exact t.trans_eq (mul_comm _ _)

theorem budget_step {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hne : budget p ≠ budget q) :
    2 * budget p ≤ budget q := by
  rcases hp.eq_or_lt with he|hp
  · subst p
    simpa [budget] using (h.trans (le_budget q))
  have hq := hp.trans_le h
  rw [budget, budget, ite_eq_left hp, ite_eq_left hq] at hne ⊢
  have ht : Int.clog 2 p < Int.clog 2 q :=
    lt_of_le_of_ne (Int.clog_mono_right hp h) (fun e ↦ hne (by rw [e]))
  rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) ht

variable {X S : Type} [Fintype S] [MetricSpace X] {v : S → X} {n : ℕ}

omit [Fintype S] in
theorem tail_cost (x : Fin n → X) (y : X) (a : Fin (n + 1) → S) :
    cost v (push y x) a = dist y (v (a 0)) + cost v x (Fin.tail a) := by
  obtain ⟨i, a, rfl⟩ := Fin.exists_cons a
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact cost_push y i

theorem opt_mono (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    opt v x ≤ opt v (push y x) := by
  obtain ⟨a, ha, he, _⟩ := exists_optimal v (push y x) h
  rw [← he, tail_cost]
  exact (opt_le (a := Fin.tail a) (ha.comp (Fin.succ_injective _))).trans
    (le_add_of_nonneg_left dist_nonneg)

/-- A simulation may restart from time zero at each change of budget. -/
structure Replay (v : S → X) where
  play : ∀ {n : ℕ}, (Fin n → X) → n ≤ Fintype.card S → Fin n → S
  legal : ∀ {n : ℕ} (x : Fin n → X) h, Injective (play x h)
  stable : ∀ {n : ℕ} (x : Fin n → X) (y : X) h,
    budget (opt v x) = budget (opt v (push y x)) →
    Fin.tail (play (push y x) h) = play x (Nat.le_of_succ_le h)

namespace Replay
variable [DecidableEq S] (p : Replay v)

/-- Reconcile the new replay of the past with the old one. -/
def bridge (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) : Equiv.Perm S :=
  if budget (opt v x) = budget (opt v (push y x)) then Equiv.refl S
  else (switch v x (Fin.tail (p.play (push y x) h)) (p.play x (Nat.le_of_succ_le h))
    ((p.legal _ h).comp (Fin.succ_injective _)) (p.legal _ _)).choose

theorem bridge_spec (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    let a := Fin.tail (p.play (push y x) h)
    let b := p.play x (Nat.le_of_succ_le h)
    (∀ r, p.bridge x y h (a r) = b r) ∧ potential v a (p.bridge x y h) ≤
      if budget (opt v x) = budget (opt v (push y x)) then 0 else cost v x a + cost v x b := by
  dsimp only [bridge]
  split
  · rename_i he
    exact ⟨fun r ↦ congrFun (p.stable x y h he) r, by simp [potential]⟩
  · have t := (switch v x (Fin.tail (p.play (push y x) h)) (p.play x (Nat.le_of_succ_le h))
      ((p.legal _ h).comp (Fin.succ_injective _)) (p.legal _ _)).choose_spec
    exact ⟨t.1, t.2.2⟩

/-- The live bijection, extended on used labels to remember the actual decisions. -/
def live : {n : ℕ} → (Fin n → X) → n ≤ Fintype.card S → Equiv.Perm S
  | 0, _, _ => Equiv.refl S
  | _ + 1, x, h => (p.bridge (Fin.tail x) (x 0) h).trans
      (live (Fin.tail x) (Nat.le_of_succ_le h))

theorem live_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.live (push y x) h =
      (p.bridge x y h).trans (p.live x (Nat.le_of_succ_le h)) := by
  rw [live]
  simp [push]

/-- The implemented rule. -/
def rule : Rule X S where
  run x h := p.live x h ∘ p.play x h
  legal x h := (p.live x h).injective.comp (p.legal _ _)
  past x y h := by
    funext r
    rw [live_push]
    exact congrArg (p.live x _) ((p.bridge_spec x y h).1 r)

/-- Real cost plus remaining liability, net of the current replay. -/
def balance (x : Fin n → X) (h : n ≤ Fintype.card S) :=
  cost v x (p.rule.run x h) + potential v (p.play x h) (p.live x h) - cost v x (p.play x h)

theorem balance_step (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.balance (push y x) h ≤ p.balance x (Nat.le_of_succ_le h) +
      if budget (opt v x) = budget (opt v (push y x)) then 0
      else 2 * cost v x (p.play x (Nat.le_of_succ_le h)) := by
  let a := p.play (push y x) h
  let e := p.live (push y x) h
  have ht := potential_trans v (a := Fin.tail a) (p.bridge_spec x y h).1
    (p.live x (Nat.le_of_succ_le h))
  rw [← live_push] at ht
  have hi : a 0 ∉ used (Fin.tail a) := by
    apply (inj_push (a := Fin.tail a) (i := a 0)).mp ?_ |>.1
    rw [push, Fin.cons_self_tail]
    exact p.legal _ _
  have hpay := potential_push v (Fin.tail a) e hi
  rw [push, Fin.cons_self_tail] at hpay
  have hd := dist_triangle y (v (a 0)) (v (e (a 0)))
  unfold balance
  rw [tail_cost, p.rule.past, tail_cost]
  change dist y (v (e (a 0))) + _ + potential v a e - (dist y (v (a 0)) + _) ≤ _
  have hb := (p.bridge_spec x y h).2
  change potential v (Fin.tail a) e ≤ _ at ht
  split
  · rename_i he
    rw [ite_eq_left he] at hb
    rw [p.stable x y h he] at hb ht hpay ⊢
    linarith
  · rename_i he
    rw [ite_eq_right he] at hb
    linarith

end Replay
end OnlineMetricMatching
