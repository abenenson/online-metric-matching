module

public import OnlineMetricMatching.TreeRule.NodeCost

/-!
# Serving requests with the root gains

The root is unsaturated until the last feasible request. Its one new copy
determines each irrevocable answer, even when several copies share a site. This converts the
completed trace into the rule used in the hierarchy bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {v : S → X} {n : ℕ}

theorem root_demand (x : Fin n → X) : demand univ x = n := by
  induction x using Fin.consInduction with
  | elim0 => rfl
  | cons y x ih => rw [demand_push, ih, ite_eq_left (mem_univ _)]

namespace Process
variable (p : Process v univ)

theorem root_card (x : Fin n → X) (h : n ≤ Fintype.card S) : (p.val n x).card = n := by
  simp [p.property.size, root_demand, pool, min_eq_left h]

theorem gain (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    ∃ i, i ∉ p.val n x ∧ p.val (n + 1) (push y x) = insert i (p.val n x) :=
  singleton_gain (p.property.mono x y)
    (by rw [root_card p _ h, root_card p _ (Nat.le_of_succ_le h)])

def assign : {n : ℕ} → (Fin n → X) → n ≤ Fintype.card S → Fin n → S
  | 0, _, _ => Fin.elim0
  | _ + 1, x, h => push (p.gain (Fin.tail x) (x 0) h).choose
      (assign (Fin.tail x) (Nat.le_of_succ_le h))

theorem assign_push (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S) :
    p.assign (push y x) h =
      push (p.gain x y h).choose (p.assign x (Nat.le_of_succ_le h)) := by
  rw [assign]; simp [push]

theorem assign_spec (x : Fin n → X) (h : n ≤ Fintype.card S) :
    Injective (p.assign x h) ∧ used (p.assign x h) = p.val n x := by
  induction x using Fin.consInduction with
  | elim0 =>
    exact ⟨injective_of_subsingleton _, by
      rw [card_eq_zero.mp (p.root_card Fin.elim0 h)]; simp [used]⟩
  | cons y x ih =>
    obtain ⟨hi, hu⟩ := ih (Nat.le_of_succ_le h)
    rw [assign_push, inj_push, used_push, hu]
    exact ⟨⟨(p.gain x y h).choose_spec.1, hi⟩, (p.gain x y h).choose_spec.2.symm⟩

def rule : Rule X S where
  run x h := p.assign x h
  legal x h := (p.assign_spec x h).1
  past x y h := by rw [assign_push, push, Fin.tail_cons]

theorem cost_rule [MetricSpace X] (x : Fin n → X) (h : n ≤ Fintype.card S) :
    cost v x (p.rule.run x h) = spend v p.val x := by
  change cost v x (p.assign x h) = _
  induction x using Fin.consInduction with
  | elim0 => simp [spend, cost]
  | cons y x ih =>
    rw [assign_push, cost_push, ih (Nat.le_of_succ_le h), spend_push, add_comm]
    conv_rhs => rw [(p.gain x y h).choose_spec.2, charge_insert (p.gain x y h).choose_spec.1]

end Process
end OnlineMetricMatching.Tree
