module

public import OnlineMetricMatching.Guides.PrefixProgress
public import Mathlib.Logic.Relation

/-!
# Nested priced matchings

Reachability from the newest edge selects the alternating path. Swap every
other component back to the old optimum. Comparing the sum of the two costs
proves optimality, including at ties. The online rule uses the unique new copy. The measurable
rule chooses such a matching for every comparison table.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open Finset Function
open scoped Classical

namespace Prefix

variable {X S : Type} [MetricSpace X] [Fintype S] {b : ℕ}
  {s : S → X} {θ : X → ℝ} {x : Fin b → X}

omit [Fintype S] in
private theorem alternating {a d : Fin b → S} {j : S}
    (ha : Injective a) (hd : Injective (push j d)) :
    ∃ u v : Fin b → S, Injective u ∧ Injective (push j v) ∧
      used a ⊆ used (push j v) ∧
      ∀ i, (u i = a i ∧ v i = d i) ∨ (u i = d i ∧ v i = a i) := by
  obtain ⟨hj, hd⟩ := inj_push.mp hd
  let P := Relation.ReflTransGen (fun y z ↦ ∃ i, a i = y ∧ d i = z) j
  have hp (i) : P (d i) ↔ P (a i) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.tail ⟨i, rfl, rfl⟩⟩
    rcases h.cases_tail with he | ⟨z, hz, l, rfl, he⟩
    · exact (hj (mem_used.mpr ⟨i, he⟩)).elim
    · rwa [← hd he]
  let u := fun i ↦ if P (a i) then a i else d i
  let v := fun i ↦ if P (a i) then d i else a i
  have hu (i) : P (u i) ↔ P (a i) := by unfold u; split <;> simp [hp]
  have hv (i) : P (v i) ↔ P (a i) := by unfold v; split <;> simp [hp]
  refine ⟨u, v, ?_, inj_push.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i l h
    have he := (hu i).symm.trans ((iff_of_eq (congrArg P h)).trans (hu l))
    by_cases hi : P (a i)
    · exact ha (by simpa [u, hi, he.mp hi] using h)
    · exact hd (by simpa [u, hi, mt he.mpr hi] using h)
  · intro h
    obtain ⟨i, he⟩ := mem_used.mp h
    have hi := (hv i).mp (by rw [he])
    exact hj (mem_used.mpr ⟨i, by simpa [v, hi] using he⟩)
  · intro i l h
    have he := (hv i).symm.trans ((iff_of_eq (congrArg P h)).trans (hv l))
    by_cases hi : P (a i)
    · exact hd (by simpa [v, hi, he.mp hi] using h)
    · exact ha (by simpa [v, hi, mt he.mpr hi] using h)
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_used.mp hz
    rw [used_push, mem_insert, mem_used]
    by_cases hi : P (a i)
    · rcases hi.cases_tail with he | ⟨w, hw, l, rfl, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨l, by rw [show v l = d l from ite_eq_left hw, he]⟩
    · exact Or.inr ⟨i, by simp [v, hi]⟩
  · intro i
    by_cases h : P (a i) <;> simp [u, v, h]

/-- An online assignment and a priced optimum occupying exactly its servers. -/
structure State (s : S → X) (θ : X → ℝ) (x : Fin b → X) where
  run : Fin b → S
  legal : Injective run
  best : Fin b → S
  inj : Injective best
  same : used best = used run
  optimal : priced s x θ best = value s θ x

theorem extend (p : State s θ x) (y : X) (h : b + 1 ≤ Fintype.card S) :
    ∃ q : State s θ (push y x), Fin.tail q.run = p.run := by
  obtain ⟨d, hd, he, _⟩ := attain s θ (push y x) h
  obtain ⟨j, d, rfl⟩ := Fin.exists_cons d
  obtain ⟨u, v, hu, hv, hsub, hi⟩ := alternating p.inj hd
  have hc : priced s x θ u + priced s x θ v =
      priced s x θ p.best + priced s x θ d := by
    simp only [priced, cost, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases hi i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]; ring
  have ho : priced s (push y x) θ (push j v) = value s θ (push y x) := by
    apply le_antisymm _ (value_le s θ _ hv)
    rw [priced_push]
    rw [priced_push] at he
    linarith [p.optimal, value_le s θ x hu]
  rw [p.same] at hsub
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (used p.run).card < (used (push j v)).card by
      rw [used_card p.legal, used_card hv]; omega)
  have hr := inj_push.mpr ⟨hn, p.legal⟩
  refine ⟨⟨push i p.run, hr, push j v, hv, ?_, ho⟩, Fin.tail_cons _ _⟩
  exact (eq_of_subset_of_card_le (by rw [used_push i]; exact insert_subset hi hsub)
    (by rw [used_card hv, used_card hr])).symm

def play (s : S → X) (θ : X → ℝ) : {b : ℕ} → (x : Fin b → X) →
    b ≤ Fintype.card S → State s θ x
  | 0, x, h =>
    let a := (attain s θ x h).choose
    let ha := (attain s θ x h).choose_spec
    ⟨a, ha.1, a, ha.1, rfl, ha.2.1⟩
  | _ + 1, x, h =>
    let p := play s θ (Fin.tail x) (Nat.le_of_succ_le h)
    (show push (x 0) (Fin.tail x) = x from Fin.cons_self_tail x) ▸ (extend p (x 0) h).choose

def rule (s : S → X) (θ : X → ℝ) : Rule X S where
  run x h := (play s θ x h).run
  legal x h := (play s θ x h).legal
  past x y h := by
    rw [play]
    exact (extend (play s θ x (Nat.le_of_succ_le h)) y h).choose_spec

end Prefix

/-- Nested priced optimizers give a single rule on all feasible histories. -/
theorem guide_rule {X S : Type} [MetricSpace X] [Fintype S] (s : S → X) (θ : X → ℝ) :
    Guide s θ (Prefix.rule s θ) := by
  intro b x hb
  let p := Prefix.play s θ x hb
  refine ⟨p.best, p.inj, ?_, fun a ha ↦ p.optimal.le.trans (value_le s θ x ha)⟩
  change Set.range p.best = Set.range p.run
  ext
  rw [← mem_used, ← mem_used, p.same]

end OnlineMetricMatching.Guides
