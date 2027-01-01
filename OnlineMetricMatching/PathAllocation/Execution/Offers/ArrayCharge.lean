module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayMenuSum
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayReference

/-!
# Rounded charges at sampled game entries

`binPart_spec` computes the fixed payments and the loss of the selected bin
in one scan. Each iteration computes its menu coefficient once. The loss
series only runs on a hit, so coincident sites retain the fixed payments
without a bin loss. `charge_spec` adds the rounded tree contribution and
uses the mark of the given unit row.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCharge

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit idx ifLE)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- The finite loss bound also covers menu arithmetic and the final power. -/
def budget := ArrayLoss.budget

theorem budget_poly : RunningTime.RAM.Poly budget := ArrayLoss.budget_poly

/-- Only the selected bin needs the upper loss at the tangent point. -/
def selected (x : Expr Γ ℕ) (R : Expr Γ ℝ) (y i : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE (lit 1) (ArrayMenu.inBin x y i) (ArrayLoss.xiLoss i R) (lit 0).cast

/-- One bin contributes a fixed coefficient and possibly a loss, both at the same price. -/
def payment (run x : Expr Γ ℕ) (R : Expr Γ ℝ) (y i : Expr Γ ℕ) : Expr Γ ℝ :=
  (Expr.xi (Expr.lo i) R + selected x R y i) * ArrayMenu.F run x i

/-- Scan exactly the valid exponents, with an arbitrary surrounding scope. -/
def binPart (run x : Expr Γ ℕ) (R : Expr Γ ℝ) (y : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.sum Expr.binCount (payment run.outer x.outer R.outer y.outer idx)

/-- Full finite upper charge at one unit row and one destination. -/
def charge (run j y : Expr Γ ℕ) : Expr Γ ℝ :=
  let x := ArrayGameInput.xs j
  let R := ArrayGameInput.mark run j
  Expr.sampleL.cast ^ 10 *
    (ArrayReference.treePart run x R y + binPart run x R y)

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {run : Fin 2} {x y : X} {R : ℝ} {i : SampleMenu.B u.k}
    {r A B I J : Expr Γ ℕ} {mark : Expr Γ ℝ}

private theorem payments_eq {k : ℕ} (f ξ : SampleMenu.B k → ℝ) (hit : Option (SampleMenu.B k)) :
    (∑ i, (ξ i + (if hit = some i then ChargeGrid.loss k (ξ i) else 0)) * f i) =
      (∑ i, ξ i * f i) + ChargeGrid.binLoss k f ξ hit := by
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  cases hit with
  | none => simp [ChargeGrid.binLoss]
  | some j => simp [ChargeGrid.binLoss, mul_comm]

private theorem sum_bins {body : Expr Γ.indexed ℝ} (hb : Expr.budgetBound u.k ≤ b)
    (f : SampleMenu.B u.k → ℝ)
    (step : ∀ i : SampleMenu.B u.k,
      Reads u a (Γ := Γ.indexed) (z, i.val) s b body (f i)) :
    Reads u a z s b (Expr.sum Expr.binCount body) (∑ i, f i) := by
  refine ⟨⟨Expr.binCount_ok hb, Expr.binCount_le.trans hb, fun n hn ↦
    (step ⟨n, Finset.mem_range.mpr hn⟩).ok⟩, ?_⟩
  change (∑ n ∈ Finset.range (GameSlots.bin u.k).size, body.eval u a (z, n)) = _
  refine (GameSlots.bin u.k).sum_range _ f (fun i ↦ (step i).eval) ?_
  exact fun n hn h ↦ (h ⟨⟨n, Finset.mem_range.mpr hn⟩, rfl⟩).elim

section Bins

variable {D : SiteMetric X} {Ω : Tape X (topLevel u.k + 1)}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hb : budget u.k ≤ b) (pos : 0 < R)

include ctx hd hb pos

private theorem selected_spec (hx : Reads u a z s b A (e.symm x).val)
    (hR : Reads u a z s b mark R) (hy : Reads u a z s b B (e.symm y).val)
    (hi : Reads u a z s b I i.val) :
    Reads u a z s b (selected A mark B I) (if SampleMenu.bins u.k x y = some i then
      ChargeGrid.loss u.k (RowCharge.xi (SampleMenu.lo i) R) else 0) := by
  have test := ArrayMenu.inBin_spec ctx hd (ArrayLoss.budget_scales hb) hx hy hi
  have loss := ArrayLoss.xiLoss_spec hb hi hR pos
  refine ⟨⟨(ArrayRaw.one_le _).trans ctx.budget, test.ok, fun _ ↦ loss.ok,
    fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩, ?_⟩
  change (if 1 ≤ (ArrayMenu.inBin A B I).eval u a z then
    (ArrayLoss.xiLoss I mark).eval u a z else (↑(0 : ℕ) : ℝ)) = _
  rw [test.eval, loss.eval, Nat.cast_zero]
  by_cases h : SampleMenu.bins u.k x y = some i <;> simp [h]

private theorem payment_spec (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b A (e.symm x).val) (hR : Reads u a z s b mark R)
    (hy : Reads u a z s b B (e.symm y).val) (hi : Reads u a z s b I i.val) :
    Reads u a z s b (payment r A mark B I)
      ((RowCharge.xi (SampleMenu.lo i) R +
        (if SampleMenu.bins u.k x y = some i then
          ChargeGrid.loss u.k (RowCharge.xi (SampleMenu.lo i) R) else 0)) *
        SampleRow.F D Ω u.k (SampleTree.depth u.k) x i) := by
  have h := ArrayLoss.budget_scales hb
  have l := ArrayMenu.lo_spec h hi
  have tangent : Reads u a z s b (Expr.xi (Expr.lo I) mark)
      (RowCharge.xi (SampleMenu.lo i) R) :=
    ⟨Expr.xi_ok _ _ h l.ok hR.ok (l.eval.symm ▸ SampleMenu.lo_pos i) (hR.eval.symm ▸ pos),
      by rw [Expr.xi_eval, l.eval, hR.eval]⟩
  have t := selected_spec ctx hd hb pos hx hR hy hi
  have f := ArrayMenu.F_spec ctx hd h hr hx hi
  exact ⟨⟨⟨tangent.ok, t.ok, by intro e; cases e⟩, f.ok, by intro e; cases e⟩,
    congrArg₂ (· * ·) (congrArg₂ (· + ·) tangent.eval t.eval) f.eval⟩

/-- All fixed bin payments and the finite loss of the selected bin. -/
theorem binPart_spec (hr : Reads u a z s b r run.val) (hx : Reads u a z s b A (e.symm x).val)
    (hR : Reads u a z s b mark R) (hy : Reads u a z s b B (e.symm y).val) :
    Reads u a z s b (binPart r A mark B)
      (ChargeGrid.binPart D Ω u.k (SampleTree.depth u.k) x R y) := by
  unfold binPart ChargeGrid.binPart
  rw [← payments_eq]
  refine sum_bins (ArrayLoss.budget_scales hb) _ fun i ↦ ?_
  exact payment_spec (i := i) (I := idx) (mark := mark.outer) ctx hd hb pos
    (hr.outer i.val) (hx.outer i.val) ⟨hR.ok, hR.eval⟩ (hy.outer i.val) ⟨trivial, rfl⟩

/-- At the center, no bin is selected and only the fixed payments remain. -/
theorem binPart_self_spec (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b A (e.symm x).val) (hR : Reads u a z s b mark R)
    (hy : Reads u a z s b B (e.symm x).val) :
    Reads u a z s b (binPart r A mark B)
      (∑ i : SampleMenu.B u.k, RowCharge.xi (SampleMenu.lo i) R *
        SampleRow.F D Ω u.k (SampleTree.depth u.k) x i) := by
  have none := (SampleMenu.bins_none D u.k x hd ctx.dist_le x).mpr (dist_self x)
  simpa only [ChargeGrid.binPart, none, ChargeGrid.binLoss, add_zero] using
    binPart_spec ctx hd hb pos hr hx hR hy

end Bins

variable [Nonempty X] {t : ℕ} {j : Fin (t+1)}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

/-- Read a charge for any unit row and site, including the request site itself.
Both the tree and bin computations use the same run, site and stored or initial mark. -/
theorem charge_spec (h : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
    (hr : Reads u a z s b r run.val) (hj : Reads u a z s b J j.val)
    (hy : Reads u a z s b B (e.symm y).val) :
    Reads u a z s b (charge r J B) (G.charge j y) := by
  have hx := h.xs_read hj
  have hm := h.mark_read hr hj
  have tree := ArrayReference.treePart_spec h.raw h.hd h.hk hb (h.marks j) hr hx hm hy
  have pos := SampleRow.positive u.k _ h.hk (h.marks j).1
  have bins := binPart_spec h.raw h.hd hb pos hr hx hm hy
  have scales := ArrayLoss.budget_scales hb
  have ten : 10 ≤ b := (by decide : 10 ≤ 512).trans (Expr.budget_const scales)
  refine ⟨⟨⟨(ArrayRaw.one_le _).trans h.raw.budget, ⟨Expr.sampleL_ok scales, trivial⟩,
    ten, ten⟩, ⟨tree.ok, bins.ok, by intro he; cases he⟩, by intro he; cases he⟩, ?_⟩
  let Xj := ArrayGameInput.xs J
  let Rj := ArrayGameInput.mark r J
  change (Expr.sampleL.eval u a z : ℝ)^10 *
    ((ArrayReference.treePart r Xj Rj B).eval u a z + (binPart r Xj Rj B).eval u a z) = _
  rw [Expr.sampleL_eval, tree.eval, bins.eval, h.charge, ChargeGrid.charge_eval]
  simp only [SampleMenu.total_budget, ChargeGrid.binPart, SampleRow.F]
  cases SampleMenu.bins u.k (G.xs j) y <;> rfl

end OnlineMetricMatching.PathAllocation.ArrayCharge
