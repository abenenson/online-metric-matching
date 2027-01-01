module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayWitnessPrice
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirst

/-!
# Testing a proposed witness

`fits_spec` checks the incoming edge and every price in the image of
`OfferBudget.below`. The empty image imposes no extra condition.
`witness_spec` adds membership and proximity at a concrete dyadic radius.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayWitness

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator idx)
open SampleTree (cellData depth)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- Conjunction of two tests, with the second evaluated only after a success. -/
def both (p q : Expr Γ ℕ) := ifLE p (lit 0) (lit 0) q

/-- Transport a bit across an equivalence, including a change of decision procedure. -/
theorem iff_spec {p q : Prop} {dp : Decidable p} {dq : Decidable q} {P : Expr Γ ℕ}
    (h : Reads u a z s b P (@ite ℕ p dp 1 0)) (e : p ↔ q) :
    Reads u a z s b P (@ite ℕ q dq 1 0) := by
  refine ⟨h.ok, h.eval.trans ?_⟩
  by_cases hp : p
  · exact (ite_eq_left hp).trans (ite_eq_left (e.mp hp)).symm
  exact (ite_eq_right hp).trans (ite_eq_right (mt e.mpr hp)).symm

theorem both_spec {p q : Prop} [Decidable p] [Decidable q] {P Q : Expr Γ ℕ}
    (hp : Reads u a z s b P (if p then 1 else 0))
    (hq : Reads u a z s b Q (if q then 1 else 0)) :
    Reads u a z s b (both P Q) (if p ∧ q then 1 else 0) := by
  refine ⟨⟨hp.ok, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun _ ↦ hq.ok⟩, ?_⟩
  change (if P.eval u a z ≤ 0 then 0 else Q.eval u a z) = _
  rw [hp.eval, hq.eval]
  by_cases h : p <;> simp [h]

theorem le_spec {A C : Expr Γ ℝ} {r t : ℝ} (one : 1 ≤ b)
    (ha : Reads u a z s b A r) (hc : Reads u a z s b C t) :
    Reads u a z s b (indicator A C) (if r ≤ t then 1 else 0) := by
  refine ⟨⟨ha.ok, hc.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if A.eval u a z ≤ C.eval u a z then 1 else 0) = _
  rw [ha.eval, hc.eval]

theorem one_le (h : budget u.k ≤ b) : 1 ≤ b :=
  (by decide : 1 ≤ 512).trans (Expr.budget_const (scales_le h))

/-- A level at or above the vertex, or more than the depth below it, passes
without evaluating the price. -/
def checkLevel (run w y i : Expr Γ ℕ) (radius cap : Expr Γ ℝ) : Expr Γ ℕ :=
  let h := ArrayCells.height w
  ifLE h i (lit 1) (ifLE h (i + Expr.depth) (indicator (price run i y radius) cap) (lit 1))

/-- The incoming length is required even if the scan is vacuous. -/
def fits (run w y : Expr Γ ℕ) (radius cap : Expr Γ ℝ) : Expr Γ ℕ :=
  both (indicator (ArrayCells.len w) cap)
    (ArrayFirst.all ArrayRaw.levels
      (checkLevel run.outer w.outer y.outer idx radius.outer cap.outer))

/-- A proposed bin supplies the radius and certifies membership in the radius set. -/
def witness (run w x y j : Expr Γ ℕ) (cap : Expr Γ ℝ) : Expr Γ ℕ :=
  let radius := Expr.lo j
  both (ArrayCells.cell run w y)
    (both (indicator (ArrayMetric.sites y x).cast radius) (fits run w y radius cap))

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
    {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (ctx : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
    {v : G.H.Vertex} (hv : G.H.ht v < topLevel u.k + 1)
    {R I Z : Expr Γ ℕ} {A : Expr Γ ℝ} {y : X} {H : ℝ} {i : Fin (topLevel u.k + 1)}

local notation "D" => cellData G.D G.ω u.k (depth u.k) v hv
local notation "V" => VertexSlots.slots G.H e

variable {W P T : Expr Γ ℕ} {B : ℝ} {C : Expr Γ ℝ} {x : X}

include ctx hb

private theorem checkLevel_spec (hr : Reads u a z s b R run.val)
    (hw : Reads u a z s b W ((V).key v)) (hy : Reads u a z s b Z (e.symm y).val)
    (hi : Reads u a z s b I i.val) (ha : Reads u a z s b A H) (hc : Reads u a z s b C B) :
    Reads u a z s b (checkLevel R W Z I A C)
      (if OfferBudget.level i ∈ (D).Q → (D).price y H (OfferBudget.level i) ≤ B
        then 1 else 0) := by
  have hh := ArrayCells.height_spec ctx.raw ctx.hk (cells_le hb) hw
  have hsum : Reads u a z s b (I + Expr.depth) (i.val + depth u.k) :=
    ⟨⟨hi.ok, Expr.depth_ok (scales_le hb), Expr.depth_le.trans (scales_le hb)⟩,
      congrArg₂ Nat.add hi.eval Expr.depth_eval⟩
  have hp := le_spec (one_le hb) (price_spec ctx hb hv hr hi hy ha) hc
  have h1 : Reads u a z s b (lit 1) 1 := ⟨one_le hb, rfl⟩
  have h := ArrayCells.branch hh hi h1 (ArrayCells.branch hh hsum hp h1)
  refine ⟨h.ok, h.eval.trans ?_⟩
  simp only [SampleTree.mem_Q]
  by_cases l : G.H.ht v ≤ i.val
  · simp [l, not_lt.mpr l]
  by_cases d : G.H.ht v ≤ i.val + depth u.k <;> simp [l, lt_of_not_ge l, d]

/-- The universal test is over all sampled indices, guarded by the two
inequalities defining the finer scales. -/
theorem fits_spec (hr : Reads u a z s b R run.val)
    (hw : Reads u a z s b W ((V).key v)) (hy : Reads u a z s b Z (e.symm y).val)
    (ha : Reads u a z s b A H) (hc : Reads u a z s b C B) :
    Reads u a z s b (fits R W Z A C) (if (D).Fits y H B then 1 else 0) := by
  let test := checkLevel R.outer W.outer Z.outer idx A.outer C.outer
  let p := fun j : Fin (topLevel u.k + 1) ↦
    OfferBudget.level j ∈ (D).Q → (D).price y H (OfferBudget.level j) ≤ B
  have h := ArrayFirst.all_spec (test := test) (u := u) (a := a) (z := z) (s := s) p
    (ArrayRaw.levels_spec ctx.raw.budget) ((ArrayRaw.levels_le _).trans ctx.raw.budget)
    (one_le hb) (fun j ↦ checkLevel_spec (i := j) ctx hb hv (hr.outer j.val)
      (hw.outer j.val) (hy.outer j.val) ⟨trivial, rfl⟩ ⟨ha.ok, ha.eval⟩ ⟨hc.ok, hc.eval⟩)
  have eq : (∀ j, p j) ↔ ∀ q ∈ (D).Q, (D).price y H q ≤ B := by
    refine ⟨fun f q hq ↦ ?_, fun f j ↦ f _⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact f j (Finset.mem_image_of_mem _ hj)
  have hall : Reads u a z s b (ArrayFirst.all ArrayRaw.levels test)
      (if ∀ j, p j then 1 else 0) := iff_spec h Iff.rfl
  exact iff_spec (both_spec (le_spec (one_le hb)
    (ArrayCells.len_spec ctx.raw ctx.hk (cells_le hb) hw) hc) hall) (and_congr_right' eq)

/-- Exact witness test at a bin, with no restriction on the real cap. -/
theorem witness_spec {j : SampleMenu.B u.k} (hr : Reads u a z s b R run.val)
    (hw : Reads u a z s b W ((V).key v)) (hx : Reads u a z s b P (e.symm x).val)
    (hy : Reads u a z s b Z (e.symm y).val) (hj : Reads u a z s b I j.val)
    (hc : Reads u a z s b C B) :
    Reads u a z s b (witness R W P Z I C)
      (if (D).Witness x y (SampleMenu.lo j) B then 1 else 0) := by
  have hm : SampleMenu.lo j ∈ (D).radii := Finset.mem_image_of_mem _ j.property
  have bound : j.val ≤ b := by
    have lt := Finset.mem_range.mp j.property
    have h := (Expr.binCount_le (m := a) (v := z) (u := u)).trans (scales_le hb)
    rw [Expr.binCount_eval, SampleTree.exponents, Finset.card_range] at h
    exact lt.le.trans h
  have ha : Reads u a z s b (Expr.lo I) (SampleMenu.lo j) := by
    refine ⟨Expr.lo_ok I (scales_le hb) hj.ok (hj.eval.trans_le bound), ?_⟩
    rw [Expr.lo_eval, hj.eval]
    rfl
  have hd := ctx.raw.table hy hx
  have distRead : Reads u a z s b (ArrayMetric.sites Z P).cast (dist y x) := by
    refine ⟨⟨hd.ok, trivial⟩, ?_⟩
    rw [ctx.hd]
    simpa only [e.apply_symm_apply] using! congrArg (Nat.cast : ℕ → ℝ) hd.eval
  have mem := ArrayCells.cell_spec ctx.raw ctx.hk (cells_le hb) hr hw hy
  rw [e.apply_symm_apply] at mem
  refine iff_spec (both_spec mem (both_spec (le_spec (one_le hb) distRead ha)
    (fits_spec ctx hb hv hr hw hy ha hc))) ?_
  rw [CellData.Witness, and_iff_right hm]
  rfl

end OnlineMetricMatching.PathAllocation.ArrayWitness
