module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPoolProgram

/-!
# Initial transport and batch tables

`start_spec` installs the diagonal plan used at time zero by every batched game.
Each label contributes its ticks at just one row-major address. Comparing addresses
directly avoids decoding the cursor or choosing a representative of a repeated site.
`reset_spec` clears the physical withdrawals before each new batch. Neither command
depends on the previous table contents or the initial values of the scratch scalars.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPlanStart

open Finset LocalArrays ArrayLayout Transport
open ArraySites (Reads siteCount siteIndex)
open ArrayPool (PlanData ServiceData)
open ArrayPoolProgram (NatExpr cursor area pairs pair_rank write room)
open ArrayControls (G M)
open LocalArrays.Expr (idx lit sumN)

/-- A copy contributes a full batch of ticks at its own diagonal address. -/
def contribution : Expr Scope.empty.indexed ℕ :=
  let r := siteIndex (idx (Γ := Scope.empty))
  ArrayPool.keep cursor.outer (rowMajor r siteCount r) (G * M)

/-- Sum over copy numbers, so coincident copies retain their multiplicity. -/
def cell : NatExpr := sumN Expr.m contribution

/-- Fill the entire plan, including the zero entries away from the diagonal. -/
def start : Stmt := write 0 area cell

/-- Start a fresh vector of physical withdrawals for this request. -/
def reset : Stmt := write 4 siteCount (lit 0)

/-- Address and arithmetic bounds, plus scratch for the two fixed expressions. -/
def budget (k : ℕ) :=
  ArrayPoolProgram.budget k + ArrayControls.budget k +
    (room 0 area cell + room 4 siteCount (lit 0))

/-- A single polynomial covers both commands. -/
theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArrayPoolProgram.budget_poly ArrayControls.budget_poly) (.const _)

variable {u : Input} {a : Mem} {b n : ℕ} (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)

include hb in
/-- The same bound also covers the transport commands that consume the plan. -/
theorem pool_budget : ArrayPoolProgram.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb)

include hk hb in
private theorem fill {i d : ℕ} {Y : Type} (hi : i < 16) (len val : NatExpr)
    (hc : Reads u a () 4 b len d) (hd : d ≤ W u.k) (hr : room i len val ≤ b)
    (g : Fin d ≃ Y) (w : Y → ℕ)
    (step : ∀ y m, Reads u m () 4 b cursor (g.symm y).val → Reads u m () 4 b val (w y)) :
    Runs u b 1 {i} ∅ a (write i len val) ∧
      ServiceData ((write i len val).run u a) b (base u.k i) g w := by
  let F := fun j ↦ if h : j < d then w (g ⟨j, h⟩) else 0
  have hs : fillSlot < 4 := by decide
  have pool := pool_budget hb
  obtain ⟨safe, post⟩ := ArrayLayout.fill_spec (F := F) hk (ArrayPoolProgram.layout pool)
    i len val hi hs hc hd hr (by
      intro j hj m h
      have read := step (g ⟨j, hj⟩) m
      rw [Equiv.symm_apply_apply] at read
      simpa only [F, dite_eq_left hj] using read (scalar_spec hs h.index))
  have run : Runs u b 3 {i} ∅ a (write i len val) := Runs.of_fillN safe post hd hs
  refine ⟨run.weaken (by decide) le_rfl le_rfl, ArrayPoolProgram.table_room pool hi hd, ?_⟩
  exact fun y ↦ (post.written _ (g.symm y).isLt).trans (by simp [F])

variable {X L : Type} [Fintype X] [Fintype L] {v : L → X} {f : L ≃ Fin (Fintype.card L)}
  {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  (metric : ArrayMetric.Context u b v f x e D)

include hk hb metric in
/-- Clear slice four from arbitrary memory, preserving the row counter. -/
theorem reset_spec :
    Runs u b 1 {4} ∅ a reset ∧
      ServiceData (reset.run u a) b (base u.k 4) e 0 :=
  fill hk hb (by decide) siteCount (lit 0) metric.count (vector_le metric.sites_le)
    ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans hb)) e 0
    (fun _ _ _ ↦ ⟨Nat.zero_le _, rfl⟩)

open scoped Classical

include hk hb metric in
private theorem contribution_spec {p q : X}
    (cur : Reads u a () 4 b cursor ((pairs e).symm (p, q)).val) (l : L) :
    Reads u a (Γ := Scope.empty.indexed) ((), (f l).val) 4 b contribution
      (if (p, q) = (v l, v l) then u.k ^ 24 * u.k ^ 8 else 0) := by
  have label := metric.label (Γ := Scope.empty.indexed) (a := a) (z := ((), (f l).val))
    (s := 4) (j := idx) (c := l) ⟨trivial, rfl⟩
  have r := (e.symm (v l)).isLt
  have addr := rowMajor_spec (ArrayPoolProgram.layout (pool_budget hb)) label metric.count
    label r r (plan_le metric.sites_le metric.sites_le)
  rw [← pair_rank] at addr
  have c : ArrayControls.Valid (Γ := Scope.empty.indexed) u a ((), (f l).val) 4 b :=
    ArrayControls.valid hk ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb))
  refine ⟨⟨cur.ok, addr.ok, fun _ ↦ ⟨addr.ok, cur.ok,
    fun _ ↦ ⟨c.G_ok, c.M_ok, c.G_le, c.M_le⟩, fun _ ↦ Nat.zero_le _⟩,
    fun _ ↦ Nat.zero_le _⟩, ?_⟩
  let i := siteIndex (idx (Γ := Scope.empty))
  let y := (rowMajor i siteCount i).eval u a ((), (f l).val)
  change (if cursor.eval u a () ≤ y then
    (if y ≤ cursor.eval u a () then u.k ^ 24 * u.k ^ 8 else 0) else 0) = _
  have eq : (p, q) = (v l, v l) ↔
      ((pairs e).symm (p, q)).val = ((pairs e).symm (v l, v l)).val :=
    ⟨fun h ↦ congrArg (fun z ↦ ((pairs e).symm z).val) h,
      fun h ↦ (pairs e).symm.injective (Fin.ext h)⟩
  rw [cur.eval, show y = _ from addr.eval, if_congr eq rfl rfl]
  split_ifs <;> omega

variable (hm : u.m = Fintype.card L) (hmk : u.m ≤ u.k)

include hk hb metric hm hmk in
private theorem cell_spec {p q : X}
    (cur : Reads u a () 4 b cursor ((pairs e).symm (p, q)).val) :
    Reads u a () 4 b cell
      (diagonal (ticks (u.k ^ 24) (u.k ^ 8) (BatchedGame.capacity v)) p q) := by
  have term := contribution_spec hk hb metric cur
  constructor
  · have width := W_le (ArrayPoolProgram.layout (pool_budget hb))
    have amount : u.k ^ 24 * u.k ^ 8 ≤ b := by
      rw [← pow_add]
      exact (pow_le_W (by decide)).trans width
    refine ⟨trivial, (vector_le hmk).trans width, fun j hj ↦ ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, (f l).val = j :=
      ⟨f.symm ⟨j, lt_of_lt_of_eq hj hm⟩, by simp⟩
    exact ⟨(term l).ok, (term l).eval.trans_le (by split <;> omega)⟩
  change (∑ j ∈ range u.m, contribution.eval u a ((), j)) = _
  rw [hm, ← Fin.sum_univ_eq_sum_range]
  refine (f.sum_comp (fun j ↦ contribution.eval u a ((), j.val))).symm.trans ?_
  refine (sum_congr rfl fun l _ ↦ (term l).eval).trans ?_
  by_cases h : p = q
  · subst q
    rw [diagonal, ite_eq_left rfl, ticks, BatchedGame.capacity, sum_mul]
    exact sum_congr rfl fun l _ ↦ by simp [ite_mul]
  have ne (l : L) : (p, q) ≠ (v l, v l) := fun eq ↦
    h ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)
  simp only [diagonal, ite_eq_right h, ite_eq_right (ne _), sum_const_zero]

variable [ScanOrder X] (order : ∀ p, (ScanOrder.index p).val = (e.symm p).val)

include hk hb metric hm hmk order in
/-- Install the diagonal tick plan in natural slice zero. The metric context
supplies the site bound. The plan is independent of the game and the requests. -/
theorem start_spec :
    Runs u b 1 {0} ∅ a start ∧
      PlanData (start.run u a) b u.k (base u.k 0) e
        (diagonal (ticks (u.k ^ 24) (u.k ^ 8) (BatchedGame.capacity v))) := by
  have pool := pool_budget hb
  have small := metric.sites_le
  have count : Reads (Γ := Scope.empty) u a () 4 b siteCount (Fintype.card X) := metric.count
  have len := count.eval.trans_le ((vector_le small).trans (W_le (ArrayPoolProgram.layout pool)))
  have square : Reads u a () 4 b area (Fintype.card X * Fintype.card X) :=
    ⟨⟨count.ok, count.ok, len, len⟩, congrArg₂ Nat.mul count.eval count.eval⟩
  obtain ⟨run, data⟩ := fill hk hb (i := 0) (by decide) area cell square
    (plan_le small small) ((Nat.le_add_right ..).trans ((Nat.le_add_left ..).trans hb))
    (pairs e) (Function.uncurry
      (diagonal (ticks (u.k ^ 24) (u.k ^ 8) (BatchedGame.capacity v))))
    (fun ⟨_, _⟩ _ cur ↦ cell_spec hk hb metric hm hmk cur)
  refine ⟨run, order, small, ?_, ArrayPoolProgram.arithmetic pool, data.room, ?_⟩
  · rw [diagonal_row, ticks_total _ (BatchedGame.capacity_total v), ← hm]
    calc
      _ ≤ u.k * u.k ^ 8 * u.k ^ 24 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
      _ = u.k ^ 33 := by rw [← pow_succ', ← pow_add]
  intro p q
  have h := data.cells (p, q)
  rw [pair_rank] at h
  exact h

include hk hb metric hm hmk order in
/-- The same command realizes the entry state for every game and continuation. -/
theorem start_trace [Nonempty X] {Y : Type} (g : BatchedGame X Y (u.k ^ 24) (u.k ^ 8))
    (y : ℕ → Y) :
    Runs u b 1 {0} ∅ a start ∧
      PlanData (start.run u a) b u.k (base u.k 0) e ((g.trace v y).plan 0) :=
  start_spec hk hb metric hm hmk order

end OnlineMetricMatching.PathAllocation.ArrayPlanStart
