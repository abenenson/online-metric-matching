module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayBatchStep

/-! The batch loop carries the online plan and the sum of all physical
withdrawals already made for this request. The watch policy is fixed. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayBatch

open LocalArrays ArrayLayout Finset
open ArrayPool (PlanData ServiceData)
open ArrayPoolProgram (prepare finish plan_keep vector_keep)
open scoped Classical

variable {X L : Type} [Fintype X] [Fintype L]
  {n b : ℕ} {u : Input} {a : Mem} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
  {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}
open ArrayPlanStart (reset)
open ArrayControls (M)

private def partialSum (r : Transport.Trace X) (d i j : ℕ) (p : X) :=
  ∑ l ∈ range j, r.physical (i*d + l) p

private theorem partialSum_succ (r : Transport.Trace X) (d i j : ℕ) :
    partialSum r d i (j+1) = partialSum r d i j + r.physical (i*d+j) := by
  funext p
  exact sum_range_succ (fun l ↦ r.physical (i*d + l) p) j

variable [Nonempty X] [MetricSpace X] [ScanOrder X] [DecidableEq X] (h : Inputs u b v f x e D run Ω y) {i : ℕ}

/-- Execute one whole physical request. The order agreement is supplied
by the input plan. The mark table is required only on the observed stream.
All checks outside the solver are separate from its contract. -/
theorem batch_spec (ok : Solves Q solve cost) (hb : budget cost u.k ≤ b)
    (basic : Watch.Basic (Q u.k))
    (resetCheck : ∀ m, reset.checks (Q u.k) u m)
    (countCheck : ∀ m, ((M (Γ := Scope.empty)).code () 4).checks (Q u.k) u m)
    (prepCheck : ∀ m, prepare.checks (Q u.k) u m)
    (finishCheck : ∀ m, finish.checks (Q u.k) u m)
    (hi : i < n) (idx : a.nat 0 = i)
    (marks : ∀ j < n, (y j).2 = ArrayGameInput.markAt u a run j)
    (plan : PlanData a b u.k (base u.k 0) e (h.trace.plan (i*u.k^8))) :
    Watch.Spec (Q u.k) u b 1 {0,1,2,3,4,5,6} {0,1} a (batch solve run) ∧
    PlanData ((batch solve run).run u a) b u.k (base u.k 0) e (h.trace.plan ((i+1)*u.k^8)) ∧
    ServiceData ((batch solve run).run u a) b (base u.k 4) e
      (Transport.batch (u.k^8) h.trace.physical i) := by
  obtain ⟨clear, zero⟩ := ArrayPlanStart.reset_spec (a := a) h.hk (start_le hb) h.metric
  have start : Watch.Spec (Q u.k) u b 1 {4} ∅ a reset := ⟨clear, resetCheck a⟩
  have ready := plan_keep clear.effect (by decide) plan
  have ctl : ArrayControls.Valid (Γ := Scope.empty) u (reset.run u a) () 4 b :=
    ArrayControls.valid h.hk ((ArrayGameInput.controls_le _).trans (game_le hb))
  have read : ArraySites.Reads (Γ := Scope.empty) u (reset.run u a) () 4 b M (u.k^8) :=
    ⟨ctl.M_ok, rfl⟩
  have room : 2 * (4 + (M (Γ := Scope.empty)).extra) ≤ b := (Nat.le_add_left ..).trans hb
  let I := fun j m ↦ PlanData m b u.k (base u.k 0) e (h.trace.plan (i*u.k^8+j)) ∧
    ServiceData m b (base u.k 4) e (partialSum h.trace (u.k^8) i j)
  obtain ⟨loop, ⟨donePlan, doneService⟩, _⟩ := Watch.Spec.traverse
    (c := 1) (N := {0,1,2,3,4,5,6}) (R := {0,1}) (body := unit solve run)
    basic (countCheck _) (by decide) read ctl.M_le room I (by
      intro m f _
      have eff : Effect u.k 1 ∅ ∅ (reset.run u a) (m.putN 2 0) :=
        (Effect.of_frame f (by decide)).trans (Effect.of_frame (Frame.putN m 1 0) le_rfl)
      have nil : partialSum h.trace (u.k^8) i 0 = 0 := by
        funext p
        simp [partialSum]
      unfold I
      rw [nil]
      exact ⟨plan_keep eff (by decide) ready,
        vector_keep eff (by decide) (by decide) (vector_le plan.size) zero⟩) (by
      rintro j hj m counter ⟨cur, acc⟩ eff
      have ht : i*u.k^8+j < n*u.k^8 := by
        refine (Nat.add_lt_add_left hj _).trans_le ?_
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hi
      have row : m.nat 0 = (i*u.k^8+j) / u.k^8 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos h.hk),
          Nat.div_eq_of_lt hj, zero_add]
        exact (eff.namedN 0 (by decide)).trans ((clear.effect.namedN 0 (by decide)).trans idx)
      have sub : m.nat 2 = (i*u.k^8+j) % u.k^8 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        exact counter
      obtain ⟨spec, newPlan, newService⟩ := unit_spec h ok hb prepCheck finishCheck ht row sub
        (h.marks_keep (h.marks_keep marks clear.effect) eff) cur acc
      refine ⟨spec.weaken (by decide) le_rfl le_rfl,
        (spec.effect.namedN 1 (by decide)).trans counter, ?_⟩
      have inc : Effect u.k 1 ∅ ∅ ((unit solve run).run u m)
          (((unit solve run).run u m).putN 2 (j+1)) :=
        Effect.of_frame (Frame.putN _ 1 _) le_rfl
      unfold I
      rw [← Nat.add_assoc, partialSum_succ]
      exact ⟨plan_keep inc (by decide) newPlan,
        vector_keep inc (by decide) (by decide) (vector_le plan.size) newService⟩)
  refine ⟨(start.weaken le_rfl (by decide) (by decide)).trans loop, ?_⟩
  rw [batch, Stmt.run, Nat.succ_mul]
  exact ⟨donePlan, doneService⟩

end OnlineMetricMatching.PathAllocation.ArrayBatch
