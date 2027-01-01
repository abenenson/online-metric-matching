module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayRowCycleFrame

/-! Read the pass, selected row and current request site into scalar slots 1 to 3. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRowCycle

open LocalArrays ArrayLayout
open ArrayEnsembleTests (order)
open scoped Classical

variable {X L : Type} [MetricSpace X] [Fintype X] [Fintype L]
  {n b : ℕ} {u : Input} {a m : Mem} {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} {y : ℕ → X × ℝ}
  {Q : ℕ → ScalarChecks} {solve : Fin 2 → Stmt} {cost : ℕ → ℕ}
  {h : ArrayBatch.Inputs u b v f x e D run Ω y} {r : Fin (u.k^24 * u.k^8)} {i : ℕ}

open ArraySites (Reads)
open ArrayRows (Named)
open ArrayEnsembleFrame (named_through)

private theorem request (h : ArrayBatch.Inputs u b v f x e D run Ω y)
    (hi : i < n) (idx : a.nat 0 = i) :
    Reads u a () 4 b siteExpr (e.symm (y i).1).val := by
  rw [h.hx i hi]
  apply h.metric.request (r := (⟨i, hi⟩ : Fin n).rev) (i := Expr.scalar ℕ 0)
  rw [Fin.rev_rev]
  exact ⟨(by decide : 0 < 4), idx⟩

theorem header_spec (h : ArrayBatch.Inputs u b v f x e D run Ω y)
    (hu : 1 ≤ u.m) (hb : budget cost u.k ≤ b) (st : Static Q u run)
    (draw : ∀ m : Mem, (rowExpr run).eval u m () = r.val)
    (hi : i < n) (idx : a.nat 0 = i) :
    let z := (header run).run u a
    Watch.Spec (Q u.k) u b 1 ∅ ∅ a (header run) ∧
    Named 24 z 0 i ∧ Named 24 z 1 run.val ∧ Named 24 z 2 r.val ∧
    Named 24 z 3 (e.symm (y i).1).val := by
  obtain ⟨_, selected, coin, scratch⟩ := bounds hb run
  have cap := W_le (ArraySelected.bounds selected).2.2.2
  have small : run.val ≤ b := (Nat.le_of_lt_succ run.isLt).trans
    (hu.trans ((vector_le h.hmk).trans cap))
  have pair := (Nat.le_add_right _ _).trans scratch
  have pass : Reads (Γ := Scope.empty) u a () 4 b (Expr.lit run.val) run.val := ⟨small, rfl⟩
  obtain ⟨w₁, v₁⟩ := Runs.assign (j := 1) le_rfl (by decide) pass
    ((Nat.le_add_right ..).trans pair)
  let a₁ := ((Expr.lit run.val).assign 4 1).run u a
  have row : Reads u a₁ () 4 b (rowExpr run) r.val :=
    ⟨ArrayDraw.ensemble_ok (r := Expr.lit run.val) h.hk coin small run.isLt, draw _⟩
  obtain ⟨w₂, v₂⟩ := Runs.assign (j := 2) le_rfl (by decide) row
    ((Nat.le_add_left ..).trans pair)
  let a₂ := ((rowExpr run).assign 4 2).run u a₁
  have time : a₂.nat 0 = i := (w₂.effect.namedN 0 (by decide)).trans
    ((w₁.effect.namedN 0 (by decide)).trans idx)
  obtain ⟨w₃, v₃⟩ := Runs.assign (j := 3) le_rfl (by decide) (request h hi time)
    ((Nat.le_add_left ..).trans scratch)
  have p : Watch.Spec (Q u.k) u b 1 ∅ ∅ a ((Expr.lit run.val).assign 4 1) :=
    ⟨w₁, st.pass _⟩
  have q : Watch.Spec (Q u.k) u b 2 ∅ ∅ a₁ ((rowExpr run).assign 4 2) :=
    ⟨w₂, st.row _⟩
  have z : Watch.Spec (Q u.k) u b 3 ∅ ∅ a₂ (siteExpr.assign 4 3) :=
    ⟨w₃, st.site _⟩
  have tail := q.trans (z.weaken (by decide) le_rfl le_rfl)
  have all := p.trans (tail.weaken (by decide) le_rfl le_rfl)
  exact ⟨all, named_through ⟨by decide, idx⟩ all.effect (by decide),
    named_through ⟨by decide, v₁⟩ tail.effect (by decide),
    named_through ⟨by decide, v₂⟩ w₃.effect (by decide), ⟨by decide, v₃⟩⟩

end OnlineMetricMatching.PathAllocation.ArrayRowCycle
