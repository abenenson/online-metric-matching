module

public import OnlineMetricMatching.RunningTime.Replay.ComponentPolicies

/-!
# Replay for arbitrary request sites

Scan the labeled copies to project each request to a closest site.
The projected simulation may be any joint rule with the replay cost
bound. The reduction includes motion to the projected site and allows
coincident servers and requests outside the supply.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Paths
variable {X : Type} [MetricSpace X] {n k : ℕ} (v : Fin k → X) (hk : 1 ≤ k) {C : ℝ}

def candidates (y : X) := fun i ↦ some (⟨dist y (v i),i⟩ : Entry (Fin k))

include hk in
lemma found (y : X) : (scan (candidates v y)).isSome := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨e,he,_⟩ := scan_le (candidates v y) i (d := dist y (v i)) ⟨_,rfl,le_rfl⟩
  simp [he]

def nearest (y : X) : Set.range v :=
  let i := ((scan (candidates v y)).get (found v hk y)).data
  ⟨v i,i,rfl⟩

lemma nearest_le (y : X) (i : Fin k) : dist y (nearest v hk y).val ≤ dist y (v i) := by
  obtain ⟨e,he,hv⟩ := scan_le (candidates v y) i (d := dist y (v i)) ⟨_,rfl,le_rfl⟩
  have hh := (Option.some_get (found v hk y)).trans he
  obtain ⟨j,hj⟩ := scan_source he
  simp only [candidates,Option.some.injEq] at hj
  change dist y (v ((scan (candidates v y)).get (found v hk y)).data) ≤ _
  rw [Option.some.inj hh,← hj]
  rw [← hj] at hv
  exact hv

def movement (x : Fin n → X) := ∑ r, dist (x r) (nearest v hk (x r)).val

theorem movement_le (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
    movement v hk x ≤ opt v x := by
  obtain ⟨a, _, he, _⟩ := exists_optimal v x h
  rw [← he]
  exact sum_le_sum fun r _ ↦ nearest_le v hk _ (a r)

theorem projected_opt (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
    opt (sites v) (nearest v hk ∘ x) ≤ 2 * opt v x := by
  obtain ⟨a, ha, he, _⟩ := exists_optimal v x h
  refine (opt_le ha).trans ?_
  rw [two_mul, ← he, cost, cost, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change dist (nearest v hk (x i)).val (v (a i)) ≤ _
  exact (dist_triangle_left _ _ (x i)).trans
    (add_le_add (nearest_le v hk _ _) le_rfl)

/-- A projected ratio R gives ratio 1 + 2R on the original metric. -/
theorem project_reduction (p : Algorithm (Set.range v) (Fin k)) {R : ℝ} (hR : 0 ≤ R)
    (hp : Competitive (sites v) p R) :
    Competitive v (p.map fun r ↦ r.pull (nearest v hk)) (1 + 2 * R) := by
  intro n x h
  calc
    _ ≤ movement v hk x + expected (sites v) p (nearest v hk ∘ x) h := by
      unfold expected Lottery.mean
      rw [← one_mul (movement v hk x), ← p.total, sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      change p.prob i * cost v x _ ≤ _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      unfold movement cost
      rw [← sum_add_distrib]
      exact sum_le_sum fun r _ ↦ dist_triangle (x r) (nearest v hk (x r)).val _
    _ ≤ opt v x + R * (2 * opt v x) := add_le_add (movement_le v hk x h)
      ((hp _ h).trans (mul_le_mul_of_nonneg_left (projected_opt v hk x h) hR))
    _ = _ := by ring

def algorithm (p : Lottery (Simulation (sites v))) : Algorithm X (Fin k) :=
  (p.map Simulation.rule).map fun r ↦ r.pull (nearest v hk)

theorem replay_competitive (p : Lottery (Simulation (sites v))) (hc : 0 ≤ C)
    (hp : SimulationBound p C) : Competitive v (algorithm v hk p) (1 + 24 * C) := by
  rw [show 1 + 24 * C = 1 + 2 * (12 * C) by ring]
  exact project_reduction v hk _ (by positivity) (phase_reduction p hc hp)

theorem normalized_replay [Finite X] (hc : 1 ≤ C) (hs : Normalized k C) :
    ∃ p : Lottery (Family (sites v)),
      Competitive v (algorithm v hk (p.map replay)) (1 + 24 * C) := by
  have hv : Surjective (sites v) := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have hs' : SmallAspect (Fintype.card (Fin k)) C := by
    rw [Fintype.card_fin]
    exact normalized_reduction hs
  obtain ⟨p,hp⟩ := policies hv hs' (zero_le_one.trans hc)
  exact ⟨p,replay_competitive v hk _ (zero_le_one.trans hc)
    (fun x h ↦ hp (current (sites v) x h) x h (le_budget (sites v) x h))⟩

end OnlineMetricMatching.RunningTime.Doubling
