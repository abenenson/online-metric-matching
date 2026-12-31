module

public import OnlineMetricMatching.RunningTime.Paths.LayerWork
public import OnlineMetricMatching.RunningTime.Paths.PrefixGuide

/-!
# Prefix assignment and cost in polynomially many operations

Starting with the empty assignment, the counted loop retains the new
optimal injection, stores the irrevocable recommendation and updates the
optimum by the signed increment. The matrix is supplied in memory, with
a tail represented by its starting row. The loop does not enumerate sites
or matchings and its bound is independent of all real magnitudes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Work

variable {n k : ℕ}

structure Snapshot (n k : ℕ) where
  best : Fin n → Fin k
  run : Fin n → Fin k
  amount : ℝ

def snapshot (C : Fin n → Fin k → ℝ) (h : n ≤ k) : Snapshot n k :=
  let p := optimize C h
  ⟨p.best,p.run,score C p.best⟩

def record (p : Snapshot n k) (e : Entry (Output n k)) : Snapshot (n+1) k :=
  ⟨e.data.best,push e.data.fresh p.run,p.amount + e.key⟩

def arrive (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (p : Snapshot n k) :=
  thenDo (search C w p.best) fun o ↦
    pureCost 4 (20 + 8*n) (o.map (record p))

def execute : {n : ℕ} → (Fin n → Fin k → ℝ) → Run (Option (Snapshot n k))
  | 0, _ => pureCost 1 3 (some ⟨Fin.elim0,Fin.elim0,0⟩)
  | _+1, C => thenDo (execute (Fin.tail C)) fun p ↦
    match p with
    | none => pureCost 0 2 none
    | some q => arrive (Fin.tail C) (C 0) q

lemma arrive_value (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (h : n+1 ≤ k) :
    (arrive C w (snapshot C (Nat.le_of_succ_le h))).value = some (snapshot (push w C) h) := by
  let p := optimize C (Nat.le_of_succ_le h)
  obtain ⟨e,he,hc,hq,_⟩ := search_correct C w p.best p.optimal h
  change ((search C w p.best).value.map (record _)) = _
  rw [he,Option.map_some]
  have hu : score C p.best + e.key = score (push w C) e.data.best := by
    rw [hc.increment]
    ring
  simp only [snapshot,optimize_push,record]
  change some (Snapshot.mk e.data.best (push e.data.fresh p.run) (score C p.best + e.key)) = _
  rw [hu,hq]
  rfl

lemma execute_value (C : Fin n → Fin k → ℝ) (h : n ≤ k) :
    (execute C).value = some (snapshot C h) := by
  induction C using Fin.consInduction with
  | elim0 =>
    simp [execute,pureCost,snapshot,optimize,start,score]
  | @cons n w C ih =>
    rw [execute]
    simp only [thenDo,Fin.tail_cons,Fin.cons_zero,ih (Nat.le_of_succ_le h)]
    exact arrive_value C w h

lemma arrive_steps (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (p : Snapshot n k)
    (h : n < k) : (arrive C w p).steps ≤ 128 * (k+1)^4 := by
  rw [arrive,then_steps]
  apply le_trans (Nat.add_le_add_right (search_steps C w p.best h) _)
  change 102 * (k+1)^4 + (4 + (20 + 8*n)) ≤ _
  have hk := Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 1 ≤ 4 by decide)
  rw [pow_one] at hk
  linarith

lemma execute_steps (C : Fin n → Fin k → ℝ) (h : n ≤ k) :
    (execute C).steps ≤ 4 + n * (128 * (k+1)^4) := by
  induction n with
  | zero => simp [execute,Run.steps,pureCost]
  | succ n ih =>
    rw [execute,then_steps,execute_value _ (Nat.le_of_succ_le h),add_mul,one_mul,← add_assoc]
    exact Nat.add_le_add (ih _ (Nat.le_of_succ_le h)) (arrive_steps _ _ _ h)

theorem prefix_steps (C : Fin n → Fin k → ℝ) (h : n ≤ k) :
    (execute C).value = some (snapshot C h) ∧ (execute C).steps ≤ 128 * (k+1)^5 := by
  refine ⟨execute_value C h,(execute_steps C h).trans ?_⟩
  have hm := Nat.mul_le_mul_right (128 * (k+1)^4) h
  have hp := Nat.one_le_pow 4 (k+1) (by omega)
  linarith

theorem ordinary_steps {X : Type} [MetricSpace X] (v : Fin k → X) (x : Fin n → X)
    (h : n ≤ Fintype.card (Fin k)) :
    ∃ p, (execute (ordinary v ∘ x)).value = some p ∧ p.amount = opt v x ∧
      (execute (ordinary v ∘ x)).steps ≤ 128 * (k+1)^5 := by
  obtain ⟨he,ht⟩ := prefix_steps (ordinary v ∘ x) (by simpa using h)
  exact ⟨_,he,prefixCost_eq v x h,ht⟩

end Work

end OnlineMetricMatching.RunningTime.Paths
