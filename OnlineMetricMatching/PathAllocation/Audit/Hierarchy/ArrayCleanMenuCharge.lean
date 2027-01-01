module

public import OnlineMetricMatching.PathAllocation.Audit.Hierarchy.ArrayCleanMenu
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExprControls
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayCharge

/-!
# Clean reference losses and row charges

The loss rules accept any clean argument. They certify the syntax of both
branches without using bounds on the probabilities or the logarithm error.
The final rule reads the request and its mark at the supplied unit index.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.Clean

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}
  {run i j x y : Expr Γ ℕ} {R : Expr Γ ℝ} {t : Expr Γ.indexed ℝ}

/-! ## Losses -/

theorem loss_terms : Clean s (ArrayLoss.terms (Γ := Γ)) :=
  k.succ.pow 400

theorem loss_logPartial (hR : Clean s R) (hi : Clean s i) : Clean s (Expr.logPartial R i) :=
  hi.sum ((((lit 1).cast.subR hR.outer).powR idx.succ).div (idx.cast.addR (lit 1).cast))

theorem loss_loss (hR : Clean s R) : Clean s (ArrayLoss.loss R) :=
  ifLE hR (lit 1).cast
    ((loss_logPartial hR loss_terms).addR
      ((lit 1).cast.div ((loss_terms.cast.addR (lit 1).cast).mulR hR)))
    ((lit 0).cast.subR (loss_logPartial ((lit 1).cast.div hR) loss_terms))

theorem loss_xiLoss (hj : Clean s j) (hR : Clean s R) : Clean s (ArrayLoss.xiLoss j R) :=
  loss_loss (budget_xi (budget_lo hj) hR)

theorem loss_geometric (hi : Clean s i) (ht : Clean s t) :
    Clean s (ArrayLoss.geometric i t) :=
  hi.succ.sum (((((lit 1).cast.div (lit 4).cast).powR idx).mulR
    (ifLE hi.outer idx (lit 1).cast ((lit 3).cast.div (lit 4).cast))).mulR ht)

theorem loss_reference (hi : Clean s i) (ht : Clean s t) :
    Clean s (ArrayLoss.reference i t) :=
  (((lit 1).cast.div (lit 3).cast).mulR ((lit 1).sum ht)).addR
    (((lit 2).cast.div (lit 3).cast).mulR (loss_geometric hi ht))

theorem loss_referenceLoss (ht : Clean s t) : Clean s (ArrayLoss.referenceLoss t) :=
  loss_loss (loss_reference budget_last ht)

/-! ## Reference tree -/

theorem reference_cut (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hy : Clean s y) :
    Clean s (ArrayReference.cut run i x y) :=
  ifLE (lit 1) (raw_sameRefined hr hi hy hx) (lit 0).cast (lit 2).cast

theorem reference_weight (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R)
    (hy : Clean s y) : Clean s (ArrayReference.weight run i x R y) :=
  population_uniform hr.outer hi.outer hx.outer hy.outer (hR.outer.mulR (budget_lo idx))

theorem reference_summand (hr : Clean s run) (hi : Clean s i) (hx : Clean s x) (hR : Clean s R)
    (hy : Clean s y) : Clean s (ArrayReference.summand run i x R y) :=
  (budget_level hi).mulR ((reference_cut hr hi hx hy).addR
    ((lit 2).cast.mulR (loss_referenceLoss (reference_weight hr hi hx hR hy))))

theorem reference_treePart (hr : Clean s run) (hx : Clean s x) (hR : Clean s R)
    (hy : Clean s y) : Clean s (ArrayReference.treePart run x R y) :=
  raw_levels.sum (reference_summand hr.outer idx hx.outer hR.outer hy.outer)

/-! ## Bin payments and the full charge -/

theorem charge_selected (hx : Clean s x) (hR : Clean s R) (hy : Clean s y) (hi : Clean s i) :
    Clean s (ArrayCharge.selected x R y i) :=
  ifLE (lit 1) (menu_inBin hx hy hi) (loss_xiLoss hi hR) (lit 0).cast

theorem charge_payment (hr : Clean s run) (hx : Clean s x) (hR : Clean s R)
    (hy : Clean s y) (hi : Clean s i) : Clean s (ArrayCharge.payment run x R y i) :=
  ((budget_xi (budget_lo hi) hR).addR (charge_selected hx hR hy hi)).mulR (menu_F hr hx hi)

theorem charge_binPart (hr : Clean s run) (hx : Clean s x) (hR : Clean s R) (hy : Clean s y) :
    Clean s (ArrayCharge.binPart run x R y) :=
  budget_binCount.sum (charge_payment hr.outer hx.outer hR.outer hy.outer idx)

theorem charge_charge (hr : Clean s run) (hj : Clean s j) (hy : Clean s y) :
    Clean s (ArrayCharge.charge run j y) := by
  have row := hj.divN controls_M
  have hx : Clean s (ArrayGameInput.xs j) := siteIndex row.request
  have hR : Clean s (ArrayGameInput.mark run j) :=
    ifLE hr (lit 0) (controls_reciprocal k) (table ℝ ((lit 8).add row))
  exact (budget_sampleL.cast.powLitR 10).mulR
    ((reference_treePart hr hx hR hy).addR (charge_binPart hr hx hR hy))

end OnlineMetricMatching.PathAllocation.LocalArrays.Clean
