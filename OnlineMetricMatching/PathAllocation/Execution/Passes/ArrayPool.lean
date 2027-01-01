module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Service.BatchedPolicy

/-!
# Reading a transport step from two tables

The plan is row-major, with virtual rows and physical columns. The selector
visits the slots backwards to reproduce the right fold, including ties.
Only the withdrawal and its outputs read the service table. All addresses
passed as expressions are logical indices, before odd-address encoding.

Each `_spec` proves safety and exact evaluation in any surrounding scope.
Only the count, indices and plan masses bound arithmetic loops. The grid
enters a comparison and the demand is the minuend of a subtraction, so
neither needs a size bound here. A separate writer must preserve the two
input tables while materializing the results.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPool

open Finset LocalArrays Transport
open LocalArrays.Expr (idx lit ifLE sumN table acc index)
open ArraySites (Reads)

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val}
  {s b k n p q G : ℕ} {X : Type} [Fintype X] [ScanOrder X]
  {e : Fin n ≃ X} {T : Plan X} {a : X → ℕ}
  {count base grid service i j : Expr Γ ℕ} {x y : X}

/-- Arithmetic allowance in addition to the separate table address checks. -/
def budget (k : ℕ) := k + k ^ 33

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add .input (.pow 33 .input)

/-- One numbering for table layout, target selection and withdrawal. -/
structure PlanData (m : Mem) (b k p : ℕ) (e : Fin n ≃ X) (T : Plan X) : Prop where
  order : ∀ x, (ScanOrder.index x).val = (e.symm x).val
  size : n ≤ k
  total : ∑ x, row T x ≤ k ^ 33
  budget : ArrayPool.budget k ≤ b
  room : 2 * (p + n * n) ≤ b
  cells : ∀ x y, m.nat (2 * (p + ((e.symm x).val * n + (e.symm y).val)) + 1) = T x y

/-- The two tables need only coexist in the same memory. -/
structure ServiceData (m : Mem) (b q : ℕ) (e : Fin n ≃ X) (a : X → ℕ) : Prop where
  room : 2 * (q + n) ≤ b
  cells : ∀ x, m.nat (2 * (q + (e.symm x).val) + 1) = a x

def entry (count base i j : Expr Γ ℕ) := table ℕ (base + (i.mul count + j))

def oldRow (count base i : Expr Γ ℕ) :=
  sumN count (entry count.outer base.outer i.outer idx)

def selectStep (count base : Expr Γ ℕ) : Expr (Γ.push ℕ) ℕ :=
  let r := (count.lift ℕ).sub (index ℕ).succ
  let weight := oldRow (count.lift ℕ) (base.lift ℕ)
  ifLE (weight (acc ℕ)) (weight r) r (acc ℕ)

def target (count base : Expr Γ ℕ) := count.fold (lit 0) (selectStep count base)

def dest (count base grid i : Expr Γ ℕ) :=
  ifLE grid (oldRow count base i) i (target count base)

def keep (x y v : Expr Γ ℕ) :=
  ifLE x y (ifLE y x v (lit 0)) (lit 0)

def pooled (count base grid i j : Expr Γ ℕ) :=
  sumN count (keep (dest count.outer base.outer grid.outer idx) i.outer
    (entry count.outer base.outer idx j.outer))

def pooledRow (count base grid i : Expr Γ ℕ) :=
  sumN count (pooled count.outer base.outer grid.outer i.outer idx)

def earlier (count base grid i j : Expr Γ ℕ) :=
  sumN count (ifLE j.outer idx (lit 0)
    (pooled count.outer base.outer grid.outer i.outer idx))

def used (count base grid service i j : Expr Γ ℕ) :=
  ((table ℕ (service + i)).sub (earlier count base grid i j)).smaller
    (pooled count base grid i j)

def physical (count base grid service j : Expr Γ ℕ) :=
  sumN count (used count.outer base.outer grid.outer service.outer idx j.outer)

def nextPlan (count base grid service i j : Expr Γ ℕ) :=
  (pooled count base grid i j).sub (used count base grid service i j)

private theorem branch {v w : Expr Γ ℕ} {r t c d : ℕ}
    (hi : Reads u m z s b i r) (hj : Reads u m z s b j t)
    (hv : Reads u m z s b v c) (hw : Reads u m z s b w d) :
    Reads u m z s b (ifLE i j v w) (if r ≤ t then c else d) := by
  refine ⟨⟨hi.ok, hj.ok, fun _ ↦ hv.ok, fun _ ↦ hw.ok⟩, ?_⟩
  change (if i.eval u m z ≤ j.eval u m z then v.eval u m z else w.eval u m z) = _
  rw [hi.eval, hj.eval, hv.eval, hw.eval]

private theorem zero : Reads u m z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩

private theorem minus {r t : ℕ} (hi : Reads u m z s b i r)
    (hj : Reads u m z s b j t) (ht : t ≤ b) :
    Reads u m z s b (i.sub j) (r - t) := by
  refine ⟨⟨hi.ok, hj.ok, hj.eval.trans_le ht⟩, ?_⟩
  change i.eval u m z - j.eval u m z = _
  rw [hi.eval, hj.eval]

omit [ScanOrder X] in
private theorem sum_spec (e : Fin n ≃ X) {term : Expr Γ.indexed ℕ}
    (hc : Reads u m z s b count n) (hn : n ≤ b)
    (f : X → ℕ) (small : ∀ x, f x ≤ b)
    (h : ∀ x, Reads u m (Γ := Γ.indexed) (z, (e.symm x).val) s b term (f x)) :
    Reads u m z s b (sumN count term) (∑ x, f x) := by
  have atFin (r : Fin n) : Reads u m (Γ := Γ.indexed) (z, r.val) s b term (f (e r)) := by
    simpa only [Equiv.symm_apply_apply] using h (e r)
  constructor
  · refine ⟨hc.ok, hc.eval.trans_le hn, fun r hr ↦ ?_⟩
    let t : Fin n := ⟨r, hr.trans_eq hc.eval⟩
    exact ⟨(atFin t).ok, (atFin t).eval.trans_le (small _)⟩
  change ∑ r ∈ range (count.eval u m z), term.eval u m (z, r) = _
  rw [hc.eval, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e f]
  exact sum_congr rfl fun r _ ↦ (atFin r).eval

variable (D : PlanData m b k p e T)
  (hc : Reads u m z s b count n) (hp : Reads u m z s b base p)

include D in
private theorem size_le : n ≤ b := D.size.trans ((Nat.le_add_right ..).trans D.budget)

include D in
private theorem total_le : ∑ x, row T x ≤ b :=
  D.total.trans ((Nat.le_add_left ..).trans D.budget)

omit [ScanOrder X] in
private theorem cell_le (T : Plan X) (x y : X) : T x y ≤ ∑ r, row T r :=
  (single_le_sum (f := T x) (fun _ _ ↦ Nat.zero_le _) (mem_univ y)).trans
    (single_le_sum (f := row T) (fun _ _ ↦ Nat.zero_le _) (mem_univ x))

include D hc hp in
theorem entry_spec (hi : Reads u m z s b i (e.symm x).val)
    (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (entry count base i j) (T x y) := by
  have hn := size_le D
  have hi' := hi.eval.trans_lt (e.symm x).isLt
  have hj' := hj.eval.trans_lt (e.symm y).isLt
  have pos : i.eval u m z * count.eval u m z + j.eval u m z < n * n := by
    rw [hc.eval]
    refine (Nat.add_lt_add_left hj' _).trans_le ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi'
  have room := D.room
  constructor
  · refine ⟨⟨hp.ok, ⟨⟨hi.ok, hc.ok, hi'.le.trans hn, hc.eval.trans_le hn⟩,
      hj.ok, hj'.le.trans hn⟩, ?_⟩, ?_⟩
    · change i.eval u m z * count.eval u m z + j.eval u m z ≤ b
      omega
    change 2 * (base.eval u m z + (i.eval u m z * count.eval u m z + j.eval u m z)) + 1 ≤ b
    rw [hp.eval]
    omega
  change m.nat (2 * (base.eval u m z + (i.eval u m z * count.eval u m z + j.eval u m z)) + 1) = _
  rw [hp.eval, hi.eval, hc.eval, hj.eval, D.cells]

include D hc hp in
theorem oldRow_spec (hi : Reads u m z s b i (e.symm x).val) :
    Reads u m z s b (oldRow count base i) (row T x) :=
  sum_spec e hc (size_le D) (T x) (fun y ↦ (cell_le T x y).trans (total_le D))
    fun _ ↦ entry_spec D (hc.outer _) (hp.outer _) (hi.outer _) ⟨trivial, rfl⟩


private theorem slots_eq (order : ∀ x, (ScanOrder.index x).val = (e.symm x).val) :
    ScanOrder.slots X = List.ofFn e := by
  apply List.ext_getElem
  · rw [ScanOrder.length_slots, ScanOrder.size_eq_card, List.length_ofFn,
      ← Fintype.card_congr e, Fintype.card_fin]
  intro r hr hr'
  unfold ScanOrder.slots at hr ⊢
  rw [List.getElem_ofFn, List.getElem_ofFn]
  apply ScanOrder.index.injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, order, Equiv.symm_apply_apply]

include D hc hp in
private theorem selectStep_spec (t : ℕ) (ht : t < n) (w : X) :
    let v := e ⟨n - (t + 1), by omega⟩
    Reads u m (Γ := Γ.push ℕ) (z, t, (e.symm w).val) s b (selectStep count base)
      (e.symm (if row T w ≤ row T v then v else w)).val := by
  intro v
  have len : Reads u m (Γ := Γ.push ℕ) (z, t, (e.symm w).val) s b (count.lift ℕ) n :=
    ⟨hc.ok, hc.eval⟩
  have addr : Reads u m (Γ := Γ.push ℕ) (z, t, (e.symm w).val) s b (base.lift ℕ) p :=
    ⟨hp.ok, hp.eval⟩
  have old : Reads u m (Γ := Γ.push ℕ) (z, t, (e.symm w).val) s b (acc ℕ) (e.symm w).val :=
    ⟨trivial, rfl⟩
  have rev : Reads u m (Γ := Γ.push ℕ) (z, t, (e.symm w).val) s b
      ((count.lift ℕ).sub (index ℕ).succ) (e.symm v).val := by
    rw [show e.symm v = _ from e.symm_apply_apply _]
    exact minus len ⟨⟨trivial, trivial⟩, rfl⟩ (le_trans ht (size_le D))
  rw [apply_ite e.symm, apply_ite Fin.val]
  exact branch (oldRow_spec D len addr old) (oldRow_spec D len addr rev) rev old

variable [Nonempty X]

include D hc hp in
/-- After t steps the accumulator selects from the last t slots. The row
just prepended to this suffix wins any tie with the old accumulator. -/
theorem target_spec :
    Reads u m z s b (target count base)
      (e.symm (select (ScanOrder.slots X) (BatchedGame.seed X) T)).val := by
  rw [slots_eq D.order]
  let winner := fun t ↦ select ((List.ofFn e).drop (n - t)) (BatchedGame.seed X) T
  let f := fun t ↦ (e.symm (winner t)).val
  have init : (lit (Γ := Γ) 0).eval u m z = f 0 := by
    change 0 = (e.symm (select ((List.ofFn e).drop n) (BatchedGame.seed X) T)).val
    rw [← D.order, List.drop_eq_nil_of_le (by simp)]
    simp [select, BatchedGame.seed]
  have step (t : ℕ) (ht : t < count.eval u m z) :
      Reads u m (Γ := Γ.push ℕ) (z, t, f t) s b (selectStep count base) (f (t + 1)) := by
    have lt := ht.trans_eq hc.eval
    have eq : (List.ofFn e).drop (n - (t + 1)) =
        e ⟨n - (t + 1), by omega⟩ :: (List.ofFn e).drop (n - t) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
        show n - (t + 1) + 1 = n - t by omega]
    unfold f winner
    rw [eq]
    exact selectStep_spec D hc hp t lt (winner t)
  have ev := fun t ht ↦ (step t ht).eval
  refine ⟨Expr.fold_ok f init ev (Nat.zero_le _) hc.ok (hc.eval.trans_le (size_le D))
    (fun t ht ↦ (step t ht).ok), ?_⟩
  unfold target
  rw [Expr.fold_eval f init ev, hc.eval]
  simp only [f, winner, Nat.sub_self, List.drop_zero]


variable (hg : Reads u m z s b grid G)

include D hc hp hg in
private theorem dest_spec (hi : Reads u m z s b i (e.symm x).val) :
    Reads u m z s b (dest count base grid i)
      (e.symm (route G T (select (ScanOrder.slots X) (BatchedGame.seed X) T) x)).val := by
  have h := branch hg (oldRow_spec D hc hp hi) hi (target_spec D hc hp)
  unfold dest route
  by_cases hlt : row T x < G
  · simpa only [hlt, ↓reduceIte, not_le.mpr hlt] using h
  · simpa only [hlt, ↓reduceIte, le_of_not_gt hlt] using h

variable [DecidableEq X]

/-- The pooled table in the deterministic trace. -/
abbrev P (G : ℕ) (T : Plan X) :=
  pool G T (select (ScanOrder.slots X) (BatchedGame.seed X) T)

/-- The part spent from that table, in the same scan order. -/
abbrev U (G : ℕ) (T : Plan X) (a : X → ℕ) := spend (ScanOrder.slots X) (P G T) a

omit [Fintype X] [ScanOrder X] [Nonempty X] in
private theorem keep_spec {v : Expr Γ ℕ} {c : ℕ}
    (hi : Reads u m z s b i (e.symm x).val) (hj : Reads u m z s b j (e.symm y).val)
    (hv : Reads u m z s b v c) :
    Reads u m z s b (keep i j v) (if x = y then c else 0) := by
  have h := branch hi hj (branch hj hi hv zero) zero
  have eq : x = y ↔ (e.symm x).val = (e.symm y).val :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ e.symm.injective (Fin.ext h)⟩
  rw [if_congr eq rfl rfl]
  unfold keep
  convert h using 1
  split_ifs <;> omega

include D hc hp hg in
theorem pooled_spec (hi : Reads u m z s b i (e.symm x).val)
    (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (pooled count base grid i j) (P G T x y) := by
  unfold P pool
  apply sum_spec e hc (size_le D)
  · intro r
    split
    · exact (cell_le T r y).trans (total_le D)
    · exact Nat.zero_le _
  intro r
  exact keep_spec (dest_spec D (hc.outer _) (hp.outer _) (hg.outer _) ⟨trivial, rfl⟩)
    (hi.outer _) (entry_spec D (hc.outer _) (hp.outer _) ⟨trivial, rfl⟩ (hj.outer _))

include D in
private theorem pooled_total (G : ℕ) : ∑ r, row (P G T) r ≤ b := by
  rw [marginal_total]
  simp only [P, pool_col, ← marginal_total T]
  exact total_le D

include D in
private theorem pooled_le (G : ℕ) (x y : X) : P G T x y ≤ b :=
  (cell_le _ _ _).trans (pooled_total D G)

include D hc hp hg in
theorem pooledRow_spec (hi : Reads u m z s b i (e.symm x).val) :
    Reads u m z s b (pooledRow count base grid i) (row (P G T) x) :=
  sum_spec e hc (size_le D) (P G T x) (pooled_le D G x)
    fun _ ↦ pooled_spec D (hc.outer _) (hp.outer _) (hg.outer _) (hi.outer _) ⟨trivial, rfl⟩


omit [Fintype X] [ScanOrder X] [Nonempty X] in
/-- Each skipped column consumes its full capacity up to the outstanding
demand. Truncated subtraction makes the formula valid even after exhaustion. -/
theorem draw_ofFn (v : X → ℕ) (f : Fin n → X) (hf : Function.Injective f)
    (d : ℕ) (t : Fin n) :
    draw v (List.ofFn f) d (f t) =
      min (d - ∑ r, if t.val ≤ r.val then 0 else v (f r)) (v (f t)) := by
  induction n generalizing d with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases t using Fin.cases with
    | zero => simp [draw]
    | succ t =>
      have ne : f t.succ ≠ f 0 := fun h ↦ Fin.succ_ne_zero t (hf h)
      rw [draw, ite_eq_right ne, ih (fun r ↦ f r.succ) (hf.comp (Fin.succ_injective n))
        (d - v (f 0)) t]
      simp [Nat.sub_sub]

omit [Nonempty X] in
theorem draw_slots (order : ∀ x, (ScanOrder.index x).val = (e.symm x).val)
    (v : X → ℕ) (d : ℕ) (y : X) :
    draw v (ScanOrder.slots X) d y =
      min (d - ∑ r, if (e.symm y).val ≤ (e.symm r).val then 0 else v r) (v y) := by
  rw [slots_eq order, ← Equiv.sum_comp e (fun r ↦
    if (e.symm y).val ≤ (e.symm r).val then 0 else v r)]
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    draw_ofFn v e e.injective d (e.symm y)

private def before (e : Fin n ≃ X) (G : ℕ) (T : Plan X) (x y r : X) :=
  if (e.symm y).val ≤ (e.symm r).val then 0 else P G T x r

private theorem before_le (e : Fin n ≃ X) (G : ℕ) (T : Plan X) (x y r : X) :
    before e G T x y r ≤ P G T x r := by
  unfold before
  split <;> simp

include D hc hp hg in
private theorem earlier_spec (hi : Reads u m z s b i (e.symm x).val)
    (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (earlier count base grid i j) (∑ r, before e G T x y r) :=
  sum_spec e hc (size_le D) (before e G T x y)
    (fun r ↦ (before_le e G T x y r).trans (pooled_le D G x r))
    fun _ ↦ branch (hj.outer _) ⟨trivial, rfl⟩ zero
      (pooled_spec D (hc.outer _) (hp.outer _) (hg.outer _) (hi.outer _) ⟨trivial, rfl⟩)

variable (A : ServiceData m b q e a) (ha : Reads u m z s b service q)

omit [Fintype X] [ScanOrder X] [Nonempty X] [DecidableEq X] in
include A ha in
private theorem demand_spec (hi : Reads u m z s b i (e.symm x).val) :
    Reads u m z s b (table ℕ (service + i)) (a x) := by
  have pos := hi.eval.trans_lt (e.symm x).isLt
  have room := A.room
  refine ⟨⟨⟨ha.ok, hi.ok, by omega⟩, ?_⟩, ?_⟩
  · change 2 * (service.eval u m z + i.eval u m z) + 1 ≤ b
    rw [ha.eval]
    omega
  change m.nat (2 * (service.eval u m z + i.eval u m z) + 1) = _
  rw [ha.eval, hi.eval, A.cells]

include D hc hp hg A ha in
theorem used_spec (hi : Reads u m z s b i (e.symm x).val)
    (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (used count base grid service i j) (U G T a x y) := by
  have bound : ∑ r, before e G T x y r ≤ b :=
    (sum_le_sum (fun r _ ↦ before_le e G T x y r)).trans
      ((single_le_sum (f := row (P G T)) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans
        (pooled_total D G))
  have left := minus (demand_spec A ha hi) (earlier_spec D hc hp hg hi hj) bound
  have right := pooled_spec D hc hp hg hi hj
  unfold U spend
  rw [draw_slots D.order, min_def]
  exact branch left right left right

include D in
private theorem used_le (G : ℕ) (a : X → ℕ) (x y : X) : U G T a x y ≤ b :=
  (draw_le (P G T x) _ (a x) y).trans (pooled_le D G x y)

include D hc hp hg A ha in
theorem physical_spec (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (physical count base grid service j) (col (U G T a) y) :=
  sum_spec e hc (size_le D) (fun x ↦ U G T a x y) (fun x ↦ used_le D G a x y)
    fun _ ↦ used_spec D (hc.outer _) (hp.outer _) (hg.outer _) A (ha.outer _)
      ⟨trivial, rfl⟩ (hj.outer _)

include D hc hp hg A ha in
theorem nextPlan_spec (hi : Reads u m z s b i (e.symm x).val)
    (hj : Reads u m z s b j (e.symm y).val) :
    Reads u m z s b (nextPlan count base grid service i j) ((P G T - U G T a) x y) :=
  minus (pooled_spec D hc hp hg hi hj) (used_spec D hc hp hg A ha hi hj) (used_le D G a x y)

end OnlineMetricMatching.PathAllocation.ArrayPool
