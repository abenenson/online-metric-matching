module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsMemory
public import OnlineMetricMatching.PathAllocation.Rounding.SampleLevels
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRaw
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScriptTransfer

/-!
# Reading ensemble cells and row totals

`same_spec` compares cells even above the root. `split_spec` keeps the last
separating height in a scan from the leaves upwards. `total_spec` sums the
signed entries of a single row over the sites selected by the same cell test.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleTests

open LocalArrays Finset
open LocalArrays.Expr (lit ifLE index acc idx)
open ArraySites (Reads siteCount)
open scoped Classical

variable {X : Type} [Fintype X] {Γ : Scope}

/-- Number the row columns in the input's order. -/
@[instance_reducible] def order (e : Fin (Fintype.card X) ≃ X) : ScanOrder X := ⟨_, e.symm⟩

/-- Ensemble hierarchy with representatives in input order and the route metric. -/
def L {m : ℕ} (e : Fin (Fintype.card X) ≃ X) (D : SiteMetric X) (Ω : Tape X (m+1)) :
    @Levels X (SampleTree.H D Ω).leafMetric :=
  (SampleTree.H D Ω).levels e.symm

/-- The root and every height above it have just one cell. -/
def same (run h x y : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE ArrayRaw.levels h (lit 1) (ArrayRaw.sameRefined run h x y)

/-- Replace the accumulator on separation only. Zero also covers identical sites. -/
def split (run x y : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayRaw.levels.fold (lit 0)
    (ifLE (same (run.lift ℕ) (index ℕ) (x.lift ℕ) (y.lift ℕ)) (lit 0) (index ℕ) (acc ℕ))

/-- The contribution of a single column to the cell count. -/
def contribution (run base h x i y : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE (lit 1) (same run h y x) (ArrayRows.row base siteCount i y) (lit 0).cast

/-- Sum over all sites in the given cell, reading row i from the signed array. -/
def total (run base h x i : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.sum siteCount (contribution run.outer base.outer h.outer x.outer i.outer idx)

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X} {run : Fin 2}
  {Ω : Tape X (topLevel u.k + 1)} (c : ArrayRaw.Context u b e D run Ω)
  {r height x y : Expr Γ ℕ} {h : ℕ} {p q : X}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω

include c

/-- Exact zero-one cell test at an arbitrary natural height. -/
theorem same_spec (hr : Reads u a z s b r run.val) (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val) (hy : Reads u a z s b y (e.symm q).val) :
    letI := (T).leafMetric
    Reads u a z s b (same r height x y)
      (if (L e D Ω).cell h p = (L e D Ω).cell h q then 1 else 0) := by
  let _ := (T).leafMetric
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  have one := (ArrayRaw.one_le _).trans c.budget
  have below (lt : h < topLevel u.k + 1) :
      Reads u a z s b (ArrayRaw.sameRefined r height x y)
        (if (L e D Ω).cell h p = (L e D Ω).cell h q then 1 else 0) := by
    rw [L, (T).levels_cell_eq_iff, (T).node_eq lt]
    have raw := c.sameRefined (j := ⟨h, lt⟩) hr hh hx hy
    by_cases eq : D.refined Ω ⟨h, lt⟩ p = D.refined Ω ⟨h, lt⟩ q <;>
      simpa only [SampleTree.H, Equiv.apply_symm_apply, eq, ↓reduceIte] using raw
  refine ⟨⟨hn.ok, hh.ok, fun _ ↦ one, fun hnle ↦ ?_⟩, ?_⟩
  · rw [hn.eval, hh.eval] at hnle
    exact (below (lt_of_not_ge hnle)).ok
  change (if ArrayRaw.levels.eval u a z ≤ height.eval u a z then 1
    else (ArrayRaw.sameRefined r height x y).eval u a z) = _
  rw [hn.eval, hh.eval]
  split
  · next le => exact (ite_eq_left ((L e D Ω).coarse le ((L e D Ω).root p q))).symm
  · next ne => exact (below (lt_of_not_ge ne)).eval

/-- The scan agrees with the supremum used by the transfer script. -/
theorem split_spec (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x (e.symm p).val) (hy : Reads u a z s b y (e.symm q).val) :
    letI := (T).leafMetric
    Reads u a z s b (split r x y) (EnsembleScript.splitHeight (L e D Ω) p q) := by
  let _ := (T).leafMetric
  let A := L e D Ω
  let f := fun n ↦ ((range n).filter fun j ↦ A.cell j p ≠ A.cell j q).sup id
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  have test (j w : ℕ) :
      Reads u a (Γ := Γ.push ℕ) (z, j, w) s b
        (same (r.lift ℕ) (index ℕ) (x.lift ℕ) (y.lift ℕ))
        (if A.cell j p = A.cell j q then 1 else 0) :=
    same_spec c (p := p) (q := q) ⟨hr.ok, hr.eval⟩ ⟨trivial, rfl⟩
      ⟨hx.ok, hx.eval⟩ ⟨hy.ok, hy.eval⟩
  refine ⟨⟨Nat.zero_le _, hn.ok, hn.eval.trans_le ((ArrayRaw.levels_le _).trans c.budget),
    fun j _ ↦ ⟨(test j _).ok, Nat.zero_le _, fun _ ↦ trivial, fun _ ↦ trivial⟩⟩, ?_⟩
  refine (Expr.fold_eval f (by simp [f]; rfl) ?_).trans ?_
  · intro j _
    change (if (same (r.lift ℕ) (index ℕ) (x.lift ℕ) (y.lift ℕ)).eval u a (z, j, f j)
      ≤ 0 then j else f j) = f (j+1)
    rw [(test j (f j)).eval]
    have bound : f j ≤ j := Finset.sup_le fun k hk ↦ (mem_range.mp (mem_filter.mp hk).1).le
    by_cases he : A.cell j p = A.cell j q
    · simp [f, range_add_one, filter_insert, he]
    · simp [f, range_add_one, filter_insert, he, sup_eq_left.mpr bound]
  rw [hn.eval]
  change f A.top = f (A.top+1)
  simp [f, range_add_one, filter_insert, A.root p q]

/-- Exact row totals, with no sign or balance restriction on the represented rows. -/
theorem total_spec {d n rb tb : ℕ} {st : EnsembleScript.State d X n}
    {base row : Expr Γ ℕ} {i : Fin d}
    (f : @ArrayRows.Fits X (order e) d n rb tb b)
    (rep : @ArrayRows.Rep X (order e) d n rb tb a st)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h) (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) :
    letI := (T).leafMetric
    Reads u a z s b (total r base height x row) ((L e D Ω).count st.rows h p i : ℝ) := by
  let _ := (T).leafMetric
  let _ := order e
  let term := contribution r.outer base.outer height.outer x.outer row.outer idx
  let g := fun q ↦ if (L e D Ω).cell h q = (L e D Ω).cell h p then st.rows i q else 0
  have ht (j : Fin (Fintype.card X)) :
      Reads u a (Γ := Γ.indexed) (z, j.val) s b term (g (e j) : ℝ) := by
    have hj : Reads u a (Γ := Γ.indexed) (z, j.val) s b idx (e.symm (e j)).val :=
      ⟨trivial, by rw [e.symm_apply_apply]; rfl⟩
    have test := same_spec c (hr.outer _) (hh.outer _) hj (hx.outer _)
    have value := ArrayRows.row_spec f rep (y := e j) (hb.outer _) c.count (hi.outer _) hj
    refine ⟨⟨f.one, test.ok, fun _ ↦ value.ok, fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩, ?_⟩
    change (if 1 ≤ (same r.outer height.outer idx x.outer).eval u a (z, j.val)
      then (ArrayRows.row base.outer siteCount row.outer idx).eval u a (z, j.val)
      else (↑(0 : ℕ) : ℝ)) = _
    rw [test.eval, value.eval]
    by_cases he : (L e D Ω).cell h (e j) = (L e D Ω).cell h p <;> simp [g, he]
  have hc := c.count (a := a) (z := z) (s := s)
  refine ⟨⟨hc.ok, hc.eval.trans_le f.count, fun j hj ↦ (ht ⟨j, hj.trans_eq hc.eval⟩).ok⟩, ?_⟩
  change (∑ j ∈ range (siteCount.eval u a z), term.eval u a (z, j)) = ((∑ q, g q : ℤ) : ℝ)
  rw [hc.eval, ← Fin.sum_univ_eq_sum_range, Int.cast_sum, ← e.sum_comp (fun q ↦ (g q : ℝ))]
  exact sum_congr rfl fun j _ ↦ (ht j).eval

end OnlineMetricMatching.PathAllocation.ArrayEnsembleTests
