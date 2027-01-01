module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayPopulationMenu

/-!
# Tests for the sampled menu

The lower endpoint belongs to a distance bin and its double does not.
The analogous test for optional radii also checks for a refined split.
`below` implements the strict level order and inclusive depth bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMenu

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

/-- Test the two endpoints using the distance between numbered sites. -/
def inBin (x y a : Expr Γ ℕ) : Expr Γ ℕ :=
  let d := (ArrayMetric.sites x y).cast
  ifLE (Expr.lo a) d (ifLE ((lit 2).cast * Expr.lo a) d (lit 0) (lit 1)) (lit 0)

/-- Is j strictly below i and within the retained depth? -/
def below (i j : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE i j (lit 0) (indicator i (j.add Expr.depth))

/-- The optional radius must be in range and the parent ball must split. -/
def allowed (run x i a j h : Expr Γ ℕ) : Expr Γ ℕ :=
  let r := Expr.lo h
  ifLE (Expr.lo a) r (ifLE (Expr.level j / (lit 64).cast) r
    (lit 0) (ArrayPopulation.split run i x r)) (lit 0)

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i j : Fin (topLevel u.k + 1)} {x y : X} {a h : SampleMenu.B u.k}
    {R A B I J L H : Expr Γ ℕ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hb : Expr.budgetBound u.k ≤ b)

include hb in
/-- Read the dyadic lower endpoint from any valid bin number. -/
theorem lo_spec (ha : Reads u m z s b L a.val) :
    Reads u m z s b (Expr.lo L) (SampleMenu.lo a) := by
  have h : a.val < SampleTree.top u.k + 1 := Finset.mem_range.mp a.property
  have len : SampleTree.top u.k + 1 ≤ b :=
    (Expr.binCount_le (m := m) (v := z)).trans hb
  refine ⟨Expr.lo_ok _ hb ha.ok (ha.eval.trans_le (h.le.trans len)), ?_⟩
  rw [Expr.lo_eval, ha.eval]
  rfl

omit [MetricSpace X] in
include ctx hb in
/-- Read the geometric scale at a sampled level. -/
theorem level_spec (hi : Reads u m z s b I i.val) :
    Reads u m z s b (Expr.level I) (OfferBudget.level i) := by
  have len := i.isLt.le.trans ((ArrayRaw.levels_le u.k).trans ctx.budget)
  refine ⟨Expr.level_ok I hb hi.ok (hi.eval.trans_le len), ?_⟩
  rw [Expr.level_eval, hi.eval]
  rfl

include ctx hd hb in
/-- The target bit agrees with the optional bin, including at zero distance. -/
theorem inBin_spec (hx : Reads u m z s b A (e.symm x).val)
    (hy : Reads u m z s b B (e.symm y).val) (ha : Reads u m z s b L a.val) :
    Reads u m z s b (inBin A B L) (if SampleMenu.bins u.k x y = some a then 1 else 0) := by
  have l := lo_spec hb ha
  have d : Reads u m z s b (ArrayMetric.sites A B).cast (dist x y) := by
    have t := ctx.table hx hy
    refine ⟨⟨t.ok, trivial⟩, ?_⟩
    change (↑((ArrayMetric.sites A B).eval u m z) : ℝ) = _
    rw [t.eval, e.apply_symm_apply, e.apply_symm_apply, hd]
  have := Expr.budget_const hb
  refine ⟨⟨l.ok, d.ok, fun _ ↦ ⟨⟨⟨show 2 ≤ b by omega, trivial⟩, l.ok,
    by intro h; cases h⟩, d.ok, fun _ ↦ Nat.zero_le _, fun _ ↦ show 1 ≤ b by omega⟩,
    fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if (Expr.lo L).eval u m z ≤ (ArrayMetric.sites A B).cast.eval u m z then
    if (↑(2 : ℕ) : ℝ) * (Expr.lo L).eval u m z ≤ (ArrayMetric.sites A B).cast.eval u m z
      then 0 else 1 else 0) = _
  rw [l.eval, d.eval, Nat.cast_ofNat]
  have bin := SampleMenu.bins_some u.k x y a
  unfold SampleMenu.InBin at bin
  split_ifs <;> grind

include hb in
/-- Comparison of indices does not require a bound on the sum j + depth. -/
theorem below_spec (hi : Reads u m z s b I i.val) (hj : Reads u m z s b J j.val) :
    Reads u m z s b (below I J)
      (if j ∈ OfferBudget.below (SampleTree.depth u.k) i then 1 else 0) := by
  have := Expr.budget_const hb
  refine ⟨⟨hi.ok, hj.ok, fun _ ↦ Nat.zero_le _, fun _ ↦
    ⟨hi.ok, ⟨hj.ok, Expr.depth_ok hb, Expr.depth_le.trans hb⟩, fun _ ↦ show 1 ≤ b by omega,
      fun _ ↦ Nat.zero_le _⟩⟩, ?_⟩
  change (if I.eval u m z ≤ J.eval u m z then 0 else
    if I.eval u m z ≤ J.eval u m z + Expr.depth.eval u m z then 1 else 0) = _
  simp only [hi.eval, hj.eval, Expr.depth_eval, OfferBudget.below, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.lt_def]
  split_ifs <;> omega

include ctx hd hb in
/-- Test the lower and strict upper radius bounds, then the split at level i. -/
theorem allowed_spec (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hi : Reads u m z s b I i.val) (ha : Reads u m z s b L a.val)
    (hj : Reads u m z s b J j.val) (hh : Reads u m z s b H h.val) :
    Reads u m z s b (allowed R A I L J H)
      (if h.val ∈ OfferBudget.radii (SampleTree.exponents u.k) (SampleMenu.lo a)
        (OfferBudget.level j) ∧ SampleMenu.split D Ω x i (SampleMenu.lo h) then 1 else 0) := by
  have l := lo_spec hb ha
  have r := lo_spec hb hh
  have q := level_spec ctx hb hj
  have t := ArrayPopulation.split_spec ctx hd hb hR hi hx r
  have := Expr.budget_const hb
  have nz : (↑(64 : ℕ) : ℝ) ≠ 0 := by norm_num
  refine ⟨⟨l.ok, r.ok, fun _ ↦ ⟨⟨q.ok, ⟨show 64 ≤ b by omega, trivial⟩, fun _ ↦ nz⟩,
    r.ok, fun _ ↦ Nat.zero_le _, fun _ ↦ t.ok⟩, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if (Expr.lo L).eval u m z ≤ (Expr.lo H).eval u m z then
    if (Expr.level J).eval u m z / (↑(64 : ℕ) : ℝ) ≤ (Expr.lo H).eval u m z then 0
    else (ArrayPopulation.split R I A (Expr.lo H)).eval u m z else 0) = _
  rw [l.eval, r.eval, q.eval, Nat.cast_ofNat, t.eval]
  simp only [OfferBudget.radii, SampleMenu.lo]
  split_ifs <;> grind

end OnlineMetricMatching.PathAllocation.ArrayMenu
