module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric
public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPool

/-!
# Transport on either side of a service call

`prepare` writes the pooled virtual inventory for the solver. Once the solver
has supplied the service vector, `finish` computes the replacement, adds
the actual physical withdrawals to the batch, then installs the replacement.
The old plan is available for both computations. Only the batch update
reads its own destination, always at the first unwritten offset.

The caller supplies the site count in arbitrary memory at scratch base 4.
`table_room` and `arithmetic` discharge the numerical parts of the input
table contracts from the same polynomial budget used by both commands.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPoolProgram

open LocalArrays ArrayLayout Transport
open ArrayPool (PlanData ServiceData P U)
open ArraySites (Reads siteCount)
open ArrayControls (G)

abbrev NatExpr := Expr Scope.empty ℕ

def cursor : NatExpr := Expr.scalar ℕ fillSlot

def area : NatExpr := siteCount.mul siteCount

def totals : NatExpr := ArrayPool.pooledRow siteCount (baseE 0) G cursor

def residual : NatExpr :=
  ArrayPool.nextPlan siteCount (baseE 0) G (baseE 3)
    (cursor.divN siteCount) (cursor.modN siteCount)

def increment : NatExpr :=
  lookup ℕ 4 cursor + ArrayPool.physical siteCount (baseE 0) G (baseE 3) cursor

def write (i : ℕ) (len val : NatExpr) : Stmt :=
  Expr.fill (baseE i) len val 4 fillSlot

/-- Compute the inventory seen by the game. -/
def prepare : Stmt := write 2 siteCount totals

def stage : Stmt := write 1 area residual

def accumulate : Stmt := write 4 siteCount increment

def install : Stmt := write 0 area (lookup ℕ 1 cursor)

/-- Commit the new plan only after accounting for the physical service. -/
def finish : Stmt := .seq stage (.seq accumulate install)

def room (i : ℕ) (len val : NatExpr) :=
  2 * (4 + Expr.fillExtra (baseE i) len val fillSlot)

/-- The four fixed expression trees contribute only a constant. -/
def scratch :=
  room 2 siteCount totals + room 1 area residual + room 4 siteCount increment +
    room 0 area (lookup ℕ 1 cursor)

def budget (k : ℕ) := ArrayLayout.budget k + ArrayPool.budget k + scratch

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArrayLayout.budget_poly ArrayPool.budget_poly) (.const _)

variable {u : Input} {a m : Mem} {b c n i : ℕ} {X : Type} {e : Fin n ≃ X}
  {v : X → ℕ} {N R : Finset ℕ}

/-- Transport a vector through a command whose natural writes miss it. -/
theorem vector_keep (h : Effect u.k c N R a m) (hi : i < 16) (away : i ∉ N)
    (hn : n ≤ W u.k) (V : ServiceData a b (base u.k i) e v) :
    ServiceData m b (base u.k i) e v :=
  ⟨V.room, fun x ↦ (h.tableN i hi away _ ((e.symm x).isLt.trans_le hn)).trans
    (V.cells x)⟩

variable (hb : budget u.k ≤ b)

include hb in
theorem layout : ArrayLayout.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb)

include hb in
theorem arithmetic : ArrayPool.budget u.k ≤ b :=
  (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb)

include hb in
theorem table_room (hi : i < 16) (hn : n ≤ W u.k) : 2 * (base u.k i + n) ≤ b := by
  have stop := before (k := u.k) hi
  have h := layout hb
  unfold ArrayLayout.budget at h
  omega

include hb in
private theorem space : scratch ≤ b := (Nat.le_add_left ..).trans hb

include hb in
private theorem grid (hk : 1 ≤ u.k) : Reads (Γ := Scope.empty) u m () 4 b G (u.k ^ 24) := by
  have lit : 100 ≤ b := (Nat.le_add_left ..).trans (layout hb)
  have size : ArrayControls.Fits (Γ := Scope.empty) Expr.k u m () 4 b := ⟨hk, fun _ ↦ trivial⟩
  have len : 24 ≤ b := (by decide : 24 ≤ 100).trans lit
  have amount : u.k ^ 24 ≤ b := (pow_le_W (by decide)).trans (W_le (layout hb))
  exact ⟨(size.pow (by decide) len).safe amount, rfl⟩

include hb in
/-- One fill rule for sites and ordered pairs of sites. The step receives the
original destination cell as well as the protected tables. -/
private theorem write_spec (hk : 1 ≤ u.k) (hi : i < 16) (len val : NatExpr)
    (hc : Reads u a () 4 b len n) (hn : n ≤ W u.k) (hr : room i len val ≤ b)
    (e : Fin n ≃ X) (v : X → ℕ)
    (step : ∀ x m, Effect u.k 3 {i} ∅ a m →
      Reads u m () 4 b cursor (e.symm x).val →
      entry ℕ m (base u.k i + (e.symm x).val) = entry ℕ a (base u.k i + (e.symm x).val) →
      Reads u m () 4 b val (v x)) :
    Runs u b 3 {i} ∅ a (write i len val) ∧
      ServiceData ((write i len val).run u a) b (base u.k i) e v := by
  let f := fun j ↦ if h : j < n then v (e ⟨j, h⟩) else 0
  have hs : fillSlot < 4 := by decide
  obtain ⟨safe, post⟩ := ArrayLayout.fill_spec (F := f) hk (layout hb) i len val hi hs hc hn hr
    (by
      intro j hj m p
      have eff := Effect.of_fillN (k := u.k) p (hj.le.trans hn) hs
      have t := step (e ⟨j, hj⟩) m eff
      rw [Equiv.symm_apply_apply] at t
      exact (show f j = v (e ⟨j, hj⟩) by simp [f, hj]).symm ▸
        t (scalar_spec hs p.index) (p.suffix ℕ le_rfl))
  refine ⟨Runs.of_fillN safe post hn hs, table_room hb hi hn, fun x ↦ ?_⟩
  exact (post.written _ (e.symm x).isLt).trans (by simp [f])

variable [Fintype X] [ScanOrder X] {T : Plan X}

/-- Preserve the old row-major plan through any call that protects slice zero. -/
theorem plan_keep (h : Effect u.k c N R a m) (away : 0 ∉ N)
    (D : PlanData a b u.k (base u.k 0) e T) :
    PlanData m b u.k (base u.k 0) e T :=
  { D with
    cells := fun x y ↦ (h.tableN 0 (by decide) away _
      ((row_lt (e.symm x).isLt (e.symm y).isLt).trans_le (plan_le D.size D.size))).trans
        (D.cells x y) }

variable [Nonempty X] [DecidableEq X]
  (hc : ∀ m, Reads (Γ := Scope.empty) u m () 4 b siteCount n)
  (D : PlanData a b u.k (base u.k 0) e T)

omit [Fintype X] [ScanOrder X] [DecidableEq X] in
private theorem positive (e : Fin n ≃ X) : 0 < n :=
  Nat.zero_lt_of_lt (e.symm (Classical.arbitrary X)).isLt

include hb hc D in
/-- The game may read its pooled inventory without any initial service data. -/
theorem prepare_spec :
    Runs u b 3 {2} ∅ a prepare ∧
      ServiceData (prepare.run u a) b (base u.k 2) e (row (P (u.k ^ 24) T)) := by
  have hk := (positive e).trans_le D.size
  refine write_spec hb hk (by decide) siteCount totals (hc a) (vector_le D.size)
    ?_ e _ ?_
  · have h := space hb
    unfold scratch at h
    omega
  intro x m eff cur _
  exact ArrayPool.pooledRow_spec (plan_keep eff (by decide) D) (hc m)
    (baseE_spec hk (layout hb) (by decide)) (grid hb hk) cur

/-- Linear traversal order for a square table. -/
def pairs (e : Fin n ≃ X) : Fin (n * n) ≃ X × X :=
  finProdFinEquiv.symm.trans (e.prodCongr e)

omit [Fintype X] [ScanOrder X] [Nonempty X] [DecidableEq X] in
theorem pair_rank (x y : X) :
    ((pairs e).symm (x,y)).val = (e.symm x).val * n + (e.symm y).val := by
  change (e.symm y).val + n * (e.symm x).val = _
  rw [Nat.mul_comm, Nat.add_comm]

include hb hc in
private theorem area_spec (hn : n ≤ u.k) : Reads u a () 4 b area (n*n) := by
  have len := (hc a).eval.trans_le ((vector_le hn).trans (W_le (layout hb)))
  exact ⟨⟨(hc a).ok, (hc a).ok, len, len⟩, congrArg₂ Nat.mul (hc a).eval (hc a).eval⟩

include hb hc in
omit [Fintype X] [ScanOrder X] [DecidableEq X] in
private theorem coordinates (hn : n ≤ u.k) {x y : X}
    (cur : Reads u m () 4 b cursor ((pairs e).symm (x,y)).val) :
    Reads u m () 4 b (cursor.divN siteCount) (e.symm x).val ∧
    Reads u m () 4 b (cursor.modN siteCount) (e.symm y).val := by
  have len := cur.eval.trans_le (((pairs e).symm (x,y)).isLt.le.trans
    ((plan_le hn hn).trans (W_le (layout hb))))
  have count := hc m
  have pos := (positive e).trans_eq count.eval.symm
  have size := count.eval.trans_le ((vector_le hn).trans (W_le (layout hb)))
  refine ⟨⟨Expr.divN_ok _ _ cur.ok count.ok len pos size, ?_⟩,
    ⟨Expr.modN_ok _ _ cur.ok count.ok len pos size, ?_⟩⟩
  · refine (congrArg₂ (· / · : ℕ → ℕ → ℕ) cur.eval count.eval).trans ?_
    rw [pair_rank, Nat.add_comm,
      Nat.add_mul_div_right _ _ (positive e), Nat.div_eq_of_lt (e.symm y).isLt, zero_add]
  refine (Expr.modN_eval (u := u) (a := m) (v := ()) cursor siteCount).trans ?_
  refine (congrArg₂ (· % · : ℕ → ℕ → ℕ) cur.eval count.eval).trans ?_
  rw [pair_rank, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e.symm y).isLt]

variable {ξ prior : X → ℕ}
  (A : ServiceData a b (base u.k 3) e ξ)
  (B : ServiceData a b (base u.k 4) e prior)

include hb hc D A in
/-- Store every replacement cell separately from both source slices. -/
theorem stage_spec :
    Runs u b 3 {1} ∅ a stage ∧
      ServiceData (stage.run u a) b (base u.k 1) (pairs e)
        (Function.uncurry (P (u.k ^ 24) T - U (u.k ^ 24) T ξ)) := by
  have hk := (positive e).trans_le D.size
  refine write_spec hb hk (by decide) area residual (area_spec hb hc D.size)
    (plan_le D.size D.size) ?_ (pairs e) _ ?_
  · have h := space hb
    unfold scratch at h
    omega
  rintro ⟨x,y⟩ m eff cur _
  obtain ⟨hx, hy⟩ := coordinates hb hc D.size cur
  exact ArrayPool.nextPlan_spec (plan_keep eff (by decide) D) (hc m)
    (baseE_spec hk (layout hb) (by decide)) (grid hb hk)
    (vector_keep eff (by decide) (by decide) (vector_le D.size) A)
    (baseE_spec hk (layout hb) (by decide)) hx hy

include D in
private theorem physical_le (ξ : X → ℕ) (y : X) :
    col (U (u.k ^ 24) T ξ) y ≤ b := by
  have h : col (U (u.k ^ 24) T ξ) y ≤ col (P (u.k ^ 24) T) y :=
    Finset.sum_le_sum fun x _ ↦ draw_le (P (u.k ^ 24) T x) _ (ξ x) y
  unfold P at h
  rw [pool_col] at h
  have total := D.total
  rw [marginal_total] at total
  exact h.trans ((Finset.single_le_sum (f := col T) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ y)).trans (total.trans ((Nat.le_add_left ..).trans D.budget)))

include hb hc D A B in
/-- Read the original batch cell, then add the column withdrawn from the
pooled plan. The increment determines the loop count. -/
theorem accumulate_spec :
    Runs u b 3 {4} ∅ a accumulate ∧
      ServiceData (accumulate.run u a) b (base u.k 4) e
        (prior + col (U (u.k ^ 24) T ξ)) := by
  have hk := (positive e).trans_le D.size
  refine write_spec hb hk (by decide) siteCount increment (hc a) (vector_le D.size)
    ?_ e _ ?_
  · have h := space hb
    unfold scratch at h
    omega
  intro y m eff cur last
  have old := lookup_spec hk (layout hb) ℕ (by decide : 4 < 16) cur
    ((e.symm y).isLt.trans_le (vector_le D.size))
  have inc := ArrayPool.physical_spec (plan_keep eff (by decide) D) (hc m)
    (baseE_spec hk (layout hb) (by decide)) (grid hb hk)
    (vector_keep eff (by decide) (by decide) (vector_le D.size) A)
    (baseE_spec hk (layout hb) (by decide)) cur
  exact ⟨⟨old.ok, inc.ok, inc.eval.trans_le (physical_le D ξ y)⟩,
    congrArg₂ Nat.add (old.eval.trans (last.trans (B.cells y))) inc.eval⟩

include D in
private theorem residual_total (ξ : X → ℕ) :
    ∑ x, row (P (u.k ^ 24) T - U (u.k ^ 24) T ξ) x ≤ u.k ^ 33 := by
  apply le_trans (b := ∑ x, row (P (u.k ^ 24) T) x)
  · exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Nat.sub_le ..
  rw [marginal_total]
  simp only [P, pool_col, ← marginal_total T]
  exact D.total

include hb hc D in
/-- Copy the staged plan back at the same linear offsets. -/
theorem install_spec (staged : ServiceData a b (base u.k 1) (pairs e)
    (Function.uncurry (P (u.k ^ 24) T - U (u.k ^ 24) T ξ))) :
    Runs u b 3 {0} ∅ a install ∧
      PlanData (install.run u a) b u.k (base u.k 0) e
        (P (u.k ^ 24) T - U (u.k ^ 24) T ξ) := by
  have hk := (positive e).trans_le D.size
  have len := plan_le D.size D.size
  have hr : room 0 area (lookup ℕ 1 cursor) ≤ b := (Nat.le_add_left ..).trans (space hb)
  obtain ⟨run, out⟩ := write_spec hb hk (by decide : 0 < 16) area (lookup ℕ 1 cursor)
    (area_spec (a := a) hb hc D.size) len hr (pairs e)
    (Function.uncurry (P (u.k ^ 24) T - U (u.k ^ 24) T ξ))
    (by
      intro xy m eff cur _
      have read := eff.lookupN hk (layout hb) (by decide : 1 < 16) (by decide) cur
        (((pairs e).symm xy).isLt.trans_le len)
      exact ⟨read.ok, read.eval.trans (staged.cells xy)⟩)
  refine ⟨run, D.order, D.size, residual_total D ξ, D.budget, out.room, fun x y ↦ ?_⟩
  have cell := out.cells (x,y)
  rw [pair_rank] at cell
  exact cell

include hb hc D A B in
/-- Execute the post-service phase. Both outputs are ready to use as
inputs of a subsequent unit, including the bound on remaining plan mass. -/
theorem finish_spec :
    Runs u b 3 {0, 1, 4} ∅ a finish ∧
    PlanData (finish.run u a) b u.k (base u.k 0) e
      (P (u.k ^ 24) T - U (u.k ^ 24) T ξ) ∧
    ServiceData (finish.run u a) b (base u.k 4) e
      (prior + col (U (u.k ^ 24) T ξ)) := by
  obtain ⟨st, tmp⟩ := stage_spec hb hc D A
  have old := plan_keep st.effect (by decide) D
  obtain ⟨inc, total⟩ := accumulate_spec hb hc old
    (vector_keep st.effect (by decide) (by decide) (vector_le D.size) A)
    (vector_keep st.effect (by decide) (by decide) (vector_le D.size) B)
  obtain ⟨put, result⟩ := install_spec hb hc (plan_keep inc.effect (by decide) old)
    (vector_keep inc.effect (by decide) (by decide) (plan_le D.size D.size) tmp)
  refine ⟨?_, result, vector_keep put.effect (by decide) (by decide) (vector_le D.size) total⟩
  exact (st.seq (inc.seq put)).weaken le_rfl (by decide) (by decide)

end OnlineMetricMatching.PathAllocation.ArrayPoolProgram
