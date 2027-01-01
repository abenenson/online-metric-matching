module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatch
public import OnlineMetricMatching.PathAllocation.Service.SampleEngineStep

/-! A prepared plan gives the live inventory of the actual trace. The solver
therefore sees exactly the prefix and pooled ticks used by the batched game. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayBatch

open LocalArrays ArrayLayout Finset
open ArrayPool (PlanData ServiceData)
open ArrayPoolProgram (prepare finish plan_keep vector_keep)
open scoped Classical

variable {X L : Type} [Fintype X] [MetricSpace X] [Fintype L]
  {n b : ℕ} {u : Input} {a : Mem} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
  {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}

/-- Read-only inputs shared by every unit of a pass. The mutable mark
table is related to the stream separately, in the memory of each call. -/
structure Inputs (u : Input) (b : ℕ) (v : L → X) (f : L ≃ Fin (Fintype.card L))
    (x : Fin n → X) (e : Fin (Fintype.card X) ≃ X) (D : SiteMetric X) (run : Fin 2)
    (Ω : Tape X (topLevel u.k + 1)) (y : ℕ → X × ℝ) : Prop where
  metric : ArrayMetric.Context u b v f x e D
  raw : ArrayRaw.Context u b e D run Ω
  hd : ∀ p r, dist p r = (D.dist p r : ℝ)
  hk : 1 ≤ u.k
  bounds : SampleParameters.Bounds u.k
  hm : u.m = Fintype.card L
  hmk : u.m ≤ u.k
  hn : u.n = n
  hnm : n ≤ u.m
  hx : ∀ j (hj : j < n), (y j).1 = x (Fin.rev ⟨j, hj⟩)
  valid : ∀ j < n, 1 / (u.k : ℝ) ≤ (y j).2 ∧ (y j).2 ≤ (u.k : ℝ)^4

theorem start_le (hb : budget cost u.k ≤ b) : ArrayPlanStart.budget u.k ≤ b :=
  (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb)

theorem game_le (hb : budget cost u.k ≤ b) : ArrayGameInput.budget u.k ≤ b :=
  (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb))

variable (h : Inputs u b v f x e D run Ω y)
include h in
theorem Inputs.marks_keep {m : Mem} {c : ℕ} {N R : Finset ℕ}
    (marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j)
    (eff : Effect u.k c N R a m) :
    ∀ j < n, (y j).2 = ArrayGameInput.markAt u m run j := by
  intro j hj
  rw [marks j hj, ArrayGameInput.markAt, ArrayGameInput.markAt]
  split
  · rfl
  exact (eff.passR j (hj.trans_le (h.hnm.trans h.hmk))).symm

variable [Nonempty X] [ScanOrder X] [DecidableEq X] {t : ℕ}

/-- The concrete online trace, with the caller's scan order. -/
abbrev Inputs.trace (h : Inputs u b v f x e D run Ω y) :=
  ((ConcreteEngine.engine X h.hk).batched D Ω v h.hk).trace v y

open Transport (row col marginal_total pool_col)
open ArrayPool (P U)

private theorem pooled_bounds (ht : t < Fintype.card L * u.k^8)
    (plan : PlanData a b u.k (base u.k 0) e (h.trace.plan t)) :
    let q := row (P (u.k^24) (h.trace.plan t))
    (∀ p, q p ≤ u.k^33) ∧ 0 < ∑ p, q p := by
  intro q
  have sum : ∑ p, q p = ∑ p, col (h.trace.plan t) p := by
    unfold q
    rw [marginal_total]
    exact sum_congr rfl fun _ _ ↦ pool_col ..
  constructor
  · intro p
    refine (single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)).trans ?_
    rw [sum, ← marginal_total]
    exact plan.total
  have stock := (((ConcreteEngine.engine X h.hk).batched D Ω v h.hk).trace_valid v y).stock t ht.le
  rw [Transport.ticks_total _ (BatchedGame.capacity_total v)] at stock
  have lt := Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos h.hk : 0 < u.k^24)
  rw [sum]
  exact Nat.pos_of_ne_zero fun hz ↦ by
    rw [show (∑ p, col (h.trace.plan t) p) = 0 from hz, zero_add] at stock
    exact lt.ne stock

/-- The solver is invoked only after pooling. Its entire service table
agrees with the trace, including entries outside the live set. -/
private theorem solve_spec (ok : Solves Q solve cost) (hb : budget cost u.k ≤ b)
    (ht : t < n * u.k^8) (hi : a.nat 0 = t / u.k^8) (hj : a.nat 2 = t % u.k^8)
    (marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j)
    (plan : PlanData a b u.k (base u.k 0) e (h.trace.plan t))
    (totals : ServiceData a b (base u.k 2) e (row (P (u.k^24) (h.trace.plan t)))) :
    Watch.Spec (Q u.k) u b 2 {3,5,6} {0,1} a (solve run) ∧
    ServiceData ((solve run).run u a) b (base u.k 3) e (h.trace.service t) := by
  have time := ht.trans_le (Nat.mul_le_mul_right _ (h.hnm.trans_eq h.hm))
  obtain ⟨limit, pos⟩ := pooled_bounds h time plan
  let ys := fun j : Fin (t / u.k^8 + 1) ↦ y j.val
  let q := row (P (u.k^24) (h.trace.plan t))
  have lt (j : Fin (t / u.k^8 + 1)) : j.val < n :=
    (Nat.le_of_lt_succ j.isLt).trans_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos h.hk)).mpr ht)
  have ctx := ArrayGameInput.context (s := 4) (a := a) (y := ys) (q := q)
    h.metric h.raw h.hd h.hk h.bounds (game_le hb) h.hm h.hmk h.hn h.hnm ht
    (fun j hj ↦ h.hx _ hj) (fun j ↦ h.valid _ (lt j)) (fun j ↦ marks _ (lt j))
    limit pos totals.cells
  have cost_le : cost u.k ≤ b :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb))
  obtain ⟨spec, out⟩ := ok ctx cost_le hi hj plan.order
  have live : ∃ p, 0 < q p := by
    obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨p, Nat.pos_of_ne_zero hp⟩
  have play := (ConcreteEngine.engine X h.hk).batched_play D Ω v h.hk time ys q live
  refine ⟨spec, ArrayPoolProgram.table_room (ArrayPlanStart.pool_budget (start_le hb))
    (by decide) (vector_le plan.size), fun p ↦ (out p).trans (congrFun play p).symm⟩

private theorem advance (t : ℕ) :
    h.trace.plan (t+1) =
      P (u.k^24) (h.trace.plan t) - U (u.k^24) (h.trace.plan t) (h.trace.service t) := by
  simp only [Inputs.trace, BatchedGame.trace, Transport.Trace.online, Transport.Trace.run]
  rw [Transport.Trace.states]

private theorem physical (t : ℕ) :
    h.trace.physical t = col (U (u.k^24) (h.trace.plan t) (h.trace.service t)) := rfl

/-- Advance one unit and add the physical column withdrawals to the
accumulator. The enclosing request and substep counters both survive. -/
theorem unit_spec {prior : X → ℕ} (ok : Solves Q solve cost) (hb : budget cost u.k ≤ b)
    (prepCheck : ∀ m, prepare.checks (Q u.k) u m)
    (finishCheck : ∀ m, finish.checks (Q u.k) u m)
    (ht : t < n * u.k^8) (hi : a.nat 0 = t / u.k^8) (hj : a.nat 2 = t % u.k^8)
    (marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j)
    (plan : PlanData a b u.k (base u.k 0) e (h.trace.plan t))
    (acc : ServiceData a b (base u.k 4) e prior) :
    Watch.Spec (Q u.k) u b 2 {0,1,2,3,4,5,6} {0,1} a (unit solve run) ∧
    PlanData ((unit solve run).run u a) b u.k (base u.k 0) e (h.trace.plan (t+1)) ∧
    ServiceData ((unit solve run).run u a) b (base u.k 4) e (prior + h.trace.physical t) := by
  have pool := ArrayPlanStart.pool_budget (start_le hb)
  have count : ∀ m, ArraySites.Reads (Γ := Scope.empty) u m () 4 b
      ArraySites.siteCount (Fintype.card X) := fun _ ↦ h.metric.count
  obtain ⟨prep, totals⟩ := ArrayPoolProgram.prepare_spec pool count plan
  have before := plan_keep prep.effect (by decide) plan
  obtain ⟨sol, service⟩ := solve_spec h ok hb ht
    ((prep.effect.namedN 0 (by decide)).trans hi) ((prep.effect.namedN 1 (by decide)).trans hj)
    (h.marks_keep marks prep.effect) before totals
  have old := vector_keep prep.effect (by decide) (by decide) (vector_le plan.size) acc
  obtain ⟨fin, next, total⟩ := ArrayPoolProgram.finish_spec pool count
    (plan_keep sol.effect (by decide) before) service
    (vector_keep sol.effect (by decide) (by decide) (vector_le plan.size) old)
  have first : Watch.Spec (Q u.k) u b 3 {2} ∅ a prepare := ⟨prep, prepCheck _⟩
  have last : Watch.Spec (Q u.k) u b 3 {0,1,4} ∅
      ((solve run).run u (prepare.run u a)) finish := ⟨fin, finishCheck _⟩
  refine ⟨?_, ?_⟩
  · exact ((first.weaken (by decide : 2 ≤ 3) le_rfl le_rfl).seq
      (sol.seq (last.weaken (by decide) le_rfl le_rfl))).weaken le_rfl (by decide) (by decide)
  rw [unit, Stmt.run, Stmt.run, advance h, physical h]
  exact ⟨next, total⟩

end OnlineMetricMatching.PathAllocation.ArrayBatch
