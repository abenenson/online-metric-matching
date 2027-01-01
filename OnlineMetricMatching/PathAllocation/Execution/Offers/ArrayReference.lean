module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayLoss
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayPopulation
public import OnlineMetricMatching.PathAllocation.Charge.ChargeGrid

/-!
# Tree charge from sampled names

At each sampled level the refined equality test gives the cut. The same
names determine the uniform weights for the marked balls. The final ball
covers the target, so the finite loss has a positive argument.
`treePart_spec` combines these readings for any surrounding loop indices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayReference

open LocalArrays
open LocalArrays.Expr (idx lit rewardLit ifLE)
open ArraySites (Reads)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

/-- Zero for equal refined names and two otherwise. -/
def cut (run i x y : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE (lit 1) (ArrayRaw.sameRefined run i y x) (rewardLit 0) (rewardLit 2)

/-- Uniform mass of the target name on the ball of radius R times two to the inner index. -/
def weight (run i x : Expr Γ ℕ) (R : Expr Γ ℝ) (y : Expr Γ ℕ) : Expr Γ.indexed ℝ :=
  ArrayPopulation.uniform run.outer i.outer x.outer y.outer (R.outer * Expr.lo idx)

/-- Scale the cut and twice the finite loss by the length of the level's edge. -/
def summand (run i x : Expr Γ ℕ) (R : Expr Γ ℝ) (y : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.level i * (cut run i x y + rewardLit 2 * ArrayLoss.referenceLoss (weight run i x R y))

/-- Sum over the sampled levels, excluding the additional singleton root. -/
def treePart (run x : Expr Γ ℕ) (R : Expr Γ ℝ) (y : Expr Γ ℕ) : Expr Γ ℝ :=
  ArrayRaw.levels.sum (summand run.outer idx x.outer R.outer y.outer)

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i : Fin (topLevel u.k + 1)} {x y : X} {R : ℝ}
    {r I A B : Expr Γ ℕ} {mark : Expr Γ ℝ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hk : 1 ≤ u.k) (hb : ArrayLoss.budget u.k ≤ b)

private theorem read_sum {n : ℕ} {count : Expr Γ ℕ} {t : Expr Γ.indexed ℝ} {f : Fin n → ℝ}
    (hn : Reads u m z s b count n) (len : n ≤ b)
    (term : ∀ i : Fin n, Reads u m (Γ := Γ.indexed) (z, i.val) s b t (f i)) :
    Reads u m z s b (count.sum t) (∑ i, f i) := by
  refine ⟨⟨hn.ok, hn.eval.trans_le len, fun j hj ↦ (term ⟨j, hj.trans_eq hn.eval⟩).ok⟩, ?_⟩
  change (∑ j ∈ Finset.range (count.eval u m z), t.eval u m (z, j)) = _
  rw [hn.eval, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (term i).eval

omit [MetricSpace X] in
include ctx hb in
/-- The test compares the destination with the source in the order used by the cut. -/
theorem cut_spec (hr : Reads u m z s b r run.val) (hi : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hy : Reads u m z s b B (e.symm y).val) :
    Reads u m z s b (cut r I A B) (ReferenceCost.cut (D.refined Ω i x) (D.refined Ω i y)) := by
  have h := ctx.sameRefined (j := i) (l := e.symm y) (t := e.symm x) hr hi hy hx
  have hc := Expr.budget_const (ArrayLoss.budget_scales hb)
  have two : 2 ≤ b := by omega
  refine ⟨⟨show 1 ≤ b by omega, h.ok, fun _ ↦ ⟨Nat.zero_le _, trivial⟩,
    fun _ ↦ ⟨two, trivial⟩⟩, ?_⟩
  change (if 1 ≤ (ArrayRaw.sameRefined r I B A).eval u m z then (↑(0 : ℕ) : ℝ)
    else ↑(2 : ℕ)) = _
  rw [h.eval, e.apply_symm_apply, e.apply_symm_apply]
  by_cases he : D.refined Ω i y = D.refined Ω i x <;> simp [ReferenceCost.cut, he]

include ctx hd hb

/-- All radii needed by the reference mixture use the same sampled level. -/
theorem weight_spec (hr : Reads u m z s b r run.val) (hi : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hR : Reads u m z s b mark R)
    (hy : Reads u m z s b B (e.symm y).val) :
    ArrayLoss.UniformReads u m z s b (weight r I A mark B)
      (SampleRow.refinedHit D Ω x R i) (SampleRow.last u.k) (D.refined Ω i y) := by
  intro j hj
  have h := ArrayLoss.budget_scales hb
  have len := (Expr.last_le (u := u) (m := m) (v := z)).trans h
  rw [Expr.last_eval] at len
  have rad : Reads u m (Γ := Γ.indexed) (z, j) s b (mark.outer * Expr.lo idx) (R * 2^j) := by
    have hjb : j ≤ b := by omega
    refine ⟨⟨hR.ok, Expr.lo_ok idx h trivial hjb, by intro e; cases e⟩, ?_⟩
    exact congrArg₂ (· * ·) hR.eval
      (Expr.lo_eval (u := u) (m := m) (v := (z, j)) (idx (Γ := Γ)))
  exact ArrayPopulation.uniform_spec ctx hd (hr.outer j) (hi.outer j) (hx.outer j)
    (hy.outer j) rad

include hk

/-- The center witnesses nonemptiness at every radius. At the final radius
the destination itself witnesses membership of its name. -/
theorem loss_spec (hmin : 1 / (u.k : ℝ) ≤ R)
    (hr : Reads u m z s b r run.val) (hi : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hR : Reads u m z s b mark R)
    (hy : Reads u m z s b B (e.symm y).val) :
    Reads u m z s b (ArrayLoss.referenceLoss (weight r I A mark B))
      (ChargeGrid.loss u.k (RowCharge.referenceLaw (SampleRow.refinedHit D Ω x R i)
        (SampleRow.last u.k) (D.refined Ω i y))) := by
  have hw := weight_spec ctx hd hb hr hi hx hR hy
  refine ArrayLoss.referenceLoss_spec hb hw (fun j ↦ ⟨D.refined Ω i x, ?_⟩) ?_
  · have hp := SampleRow.positive u.k R hk hmin
    exact ReferenceCost.mem_names (dist x) (D.refined Ω i) (by rw [dist_self]; positivity)
  · exact ReferenceCost.mem_names _ _ (SampleRow.covers D u.k x R hd ctx.dist_le hk hmin y)

/-- The contribution at one level, including the edge length. -/
theorem summand_spec (hmin : 1 / (u.k : ℝ) ≤ R)
    (hr : Reads u m z s b r run.val) (hi : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hR : Reads u m z s b mark R)
    (hy : Reads u m z s b B (e.symm y).val) :
    Reads u m z s b (summand r I A mark B)
      ((4 : ℝ)^i.val * (ReferenceCost.cut (D.refined Ω i x) (D.refined Ω i y) +
        2 * ChargeGrid.loss u.k (RowCharge.referenceLaw (SampleRow.refinedHit D Ω x R i)
          (SampleRow.last u.k) (D.refined Ω i y)))) := by
  have hc := cut_spec ctx hb hr hi hx hy
  have hl := loss_spec ctx hd hk hb hmin hr hi hx hR hy
  have h := ArrayLoss.budget_scales hb
  have two := (by decide : 2 ≤ 512).trans (Expr.budget_const h)
  have len := i.isLt.le.trans ((ArrayRaw.levels_le u.k).trans ctx.budget)
  refine ⟨⟨Expr.level_ok I h hi.ok (hi.eval.trans_le len),
    ⟨hc.ok, ⟨⟨two, trivial⟩, hl.ok, by intro e; cases e⟩, by intro e; cases e⟩,
    by intro e; cases e⟩, ?_⟩
  change (Expr.level I).eval u m z * ((cut r I A B).eval u m z +
    ↑(2 : ℕ) * (ArrayLoss.referenceLoss (weight r I A mark B)).eval u m z) = _
  rw [Expr.level_eval, hi.eval, hc.eval, Nat.cast_ofNat, hl.eval]

/-- Evaluate the tree charge for a sampled run and an admissible real mark.
The raw context and finite loss budgets cover all loops, in any surrounding scope.
Only the lower mark bound is needed for coverage. -/
theorem treePart_spec (bounds : 1 / (u.k : ℝ) ≤ R ∧ R ≤ (u.k : ℝ)^4)
    (hr : Reads u m z s b r run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hR : Reads u m z s b mark R) (hy : Reads u m z s b B (e.symm y).val) :
    Reads u m z s b (treePart r A mark B) (ChargeGrid.treePart D Ω u.k x R y) := by
  have hn : Reads u m z s b ArrayRaw.levels (topLevel u.k + 1) :=
    ArrayRaw.levels_spec ctx.budget
  have len := (ArrayRaw.levels_le u.k).trans ctx.budget
  unfold treePart ChargeGrid.treePart
  refine read_sum hn len fun i ↦ ?_
  exact summand_spec (i := i) (mark := mark.outer) ctx hd hk hb bounds.1 (hr.outer i.val)
    (I := idx) ⟨trivial, rfl⟩ (hx.outer i.val) ⟨hR.ok, hR.eval⟩ (hy.outer i.val)

end OnlineMetricMatching.PathAllocation.ArrayReference
