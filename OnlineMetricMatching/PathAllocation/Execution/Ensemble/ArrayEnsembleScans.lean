module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTests
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirst

/-!
# Read-only selections for ensemble transfers

The site searches use the input order. Row searches use the natural order,
including when several rows are extreme. All scans retain the script's
fallback even for unbalanced or signed rows. Only the leaf search loops
over heights, testing both endpoints of the path.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleScans

open LocalArrays Finset
open LocalArrays.Expr (idx lit ifLE indicator)
open ArraySites (Reads siteCount)
open ArrayEnsembleTests (order L total same total_spec same_spec)
open EnsembleScript (first zeroRow)
open scoped Classical

variable {Γ : Scope}

/-- Conjunction of two test bits. -/
def both (x y : Expr Γ ℕ) : Expr Γ ℕ := ifLE x (lit 0) (lit 0) y

/-- Union of two test bits. -/
def either (x y : Expr Γ ℕ) : Expr Γ ℕ := ifLE x (lit 0) y x

/-- The count in row i is strictly smaller than the count in row j. -/
def strict (run base h x i j : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (total run base h x j) (total run base h x i) (lit 0) (lit 1)

/-- The two nested strict tests that enable the initial repair. -/
def startTest (run base h x y i j : Expr Γ ℕ) : Expr Γ ℕ :=
  both (strict run base h x j i) (strict run base h y j i)

/-- First site with a surplus in i over j at every height through h. -/
def leaf (run base h x i j : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first siteCount x (both (same run.outer h.outer idx x.outer)
    (ArrayFirst.all h.outer.succ
      (strict run.outer.outer base.outer.outer idx idx.outer j.outer.outer i.outer.outer)))

/-- Search the parent cell for the opposite inequality at height h. -/
def repairSite (run base h x i j : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first siteCount x (both (same run.outer h.outer.succ idx x.outer)
    (strict run.outer base.outer h.outer idx i.outer j.outer))

/-- A strict improvement on i, in the direction selected by high. -/
def improves (high : Bool) (run base h x i j : Expr Γ ℕ) : Expr Γ ℕ :=
  if high then strict run base h x i j else strict run base h x j i

/-- No row improves on i. Ties pass. -/
def extreme (high : Bool) (run base rows h x i : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.all rows (indicator
    (improves high run.outer base.outer h.outer x.outer i.outer idx) (lit 0))

/-- First strict improvement, defaulting to i. -/
def better (high : Bool) (run base rows h x i : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first rows i (improves high run.outer base.outer h.outer x.outer i.outer idx)

/-- First maximum or minimum, with row zero as fallback. -/
def initial (high : Bool) (run base rows h x : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first rows (lit 0) (extreme high run.outer base.outer rows.outer h.outer x.outer idx)

/-- First row simultaneously maximal at x and minimal at y, defaulting to zero. -/
def crossing (run base rows h x y : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first rows (lit 0) (both
    (extreme true run.outer base.outer rows.outer h.outer x.outer idx)
    (extreme false run.outer base.outer rows.outer h.outer y.outer idx))

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {x y : Expr Γ ℕ} {P Q : Prop} [Decidable P] [Decidable Q]

/-- Read the intersection of two predicates. -/
theorem both_spec (hx : Reads u a z s b x (if P then 1 else 0))
    (hy : Reads u a z s b y (if Q then 1 else 0)) :
    Reads u a z s b (both x y) (if P ∧ Q then 1 else 0) := by
  refine ⟨⟨hx.ok, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun _ ↦ hy.ok⟩, ?_⟩
  change (if x.eval u a z ≤ 0 then 0 else y.eval u a z) = _
  by_cases hp : P <;> simp [hx.eval, hy.eval, hp]

/-- Read the union of two predicates. -/
theorem either_spec (hx : Reads u a z s b x (if P then 1 else 0))
    (hy : Reads u a z s b y (if Q then 1 else 0)) :
    Reads u a z s b (either x y) (if P ∨ Q then 1 else 0) := by
  refine ⟨⟨hx.ok, Nat.zero_le _, fun _ ↦ hy.ok, fun _ ↦ hx.ok⟩, ?_⟩
  change (if x.eval u a z ≤ 0 then y.eval u a z else x.eval u a z) = _
  by_cases hp : P <;> simp [hx.eval, hy.eval, hp]

variable {X : Type} [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)} (c : ArrayRaw.Context u b e D run Ω)
  {d n rb tb : ℕ} {st : EnsembleScript.State d X n}
  (f : @ArrayRows.Fits X (order e) d n rb tb b)
  (rep : @ArrayRows.Rep X (order e) d n rb tb a st)
  {r base rows height row col : Expr Γ ℕ} {h : ℕ} {p q : X} {i j : Fin d}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω
local notation "A" => L e D Ω

include c f rep

/-- Strict comparison of signed counts, including equality as failure. -/
theorem strict_spec
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) (hj : Reads u a z s b col j.val) :
    letI := (T).leafMetric
    Reads u a z s b (strict r base height x row col)
      (if (A).count st.rows h p i < (A).count st.rows h p j then 1 else 0) := by
  let _ := (T).leafMetric
  let _ := order e
  have left := total_spec c f rep hr hb hh hx hi
  have right := total_spec c f rep hr hb hh hx hj
  refine ⟨⟨right.ok, left.ok, fun _ ↦ Nat.zero_le _, fun _ ↦ f.one⟩, ?_⟩
  change (if (total r base height x col).eval u a z ≤ (total r base height x row).eval u a z
    then 0 else 1) = _
  simp only [right.eval, left.eval, Int.cast_lt, ← not_lt, ite_not]

/-- The initial repair requires both strict inequalities in the script. -/
theorem startTest_spec
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val) (hy : Reads u a z s b y (e.symm q).val)
    (hi : Reads u a z s b row i.val) (hj : Reads u a z s b col j.val) :
    letI := (T).leafMetric
    Reads u a z s b (startTest r base height x y row col)
      (if (A).count st.rows h p j < (A).count st.rows h p i ∧
        (A).count st.rows h q j < (A).count st.rows h q i then 1 else 0) := by
  let _ := (T).leafMetric
  exact both_spec (strict_spec c f rep hr hb hh hx hj hi)
    (strict_spec c f rep hr hb hh hy hj hi)

/-- Read the surplus path using the closed interval from zero to h. -/
theorem leaf_spec
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) (hj : Reads u a z s b col j.val) (hsafe : h+1 ≤ b) :
    letI := (T).leafMetric
    letI := order e
    Reads u a z s b (leaf r base height x row col)
      (e.symm (EnsembleScript.leaf A st.rows h p i j)).val := by
  let _ := (T).leafMetric
  let _ := order e
  rw [EnsembleScript.leaf_range]
  unfold leaf
  refine ArrayFirst.first_spec p _ c.count f.count hx ?_
  intro t
  have ht : Reads u a (Γ := Γ.indexed) (z, (e.symm t).val) s b idx (e.symm t).val :=
    ⟨trivial, rfl⟩
  simp only [mem_range]
  refine both_spec (same_spec c (hr.outer _) (hh.outer _) ht (hx.outer _)) ?_
  refine ArrayFirst.all_nat _ ⟨⟨(hh.outer _).ok, trivial⟩, congrArg Nat.succ hh.eval⟩
    hsafe f.one ?_
  intro k _
  exact strict_spec c f rep ((hr.outer _).outer k) ((hb.outer _).outer k) ⟨trivial, rfl⟩
    (ht.outer k) ((hj.outer _).outer k) ((hi.outer _).outer k)

/-- Read the sibling used by repair, falling back to p. -/
theorem repairSite_spec
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) (hj : Reads u a z s b col j.val) :
    letI := (T).leafMetric
    letI := order e
    Reads u a z s b (repairSite r base height x row col)
      (e.symm (first p fun t ↦
        (A).cell (h+1) t = (A).cell (h+1) p ∧
        (A).count st.rows h t i < (A).count st.rows h t j)).val := by
  let _ := (T).leafMetric
  let _ := order e
  unfold repairSite
  refine ArrayFirst.first_spec p _ c.count f.count hx ?_
  intro t
  have ht : Reads u a (Γ := Γ.indexed) (z, (e.symm t).val) s b idx (e.symm t).val :=
    ⟨trivial, rfl⟩
  have hs : Reads u a z s b height.succ (h+1) := ⟨⟨hh.ok, trivial⟩, congrArg Nat.succ hh.eval⟩
  exact both_spec (same_spec c (hr.outer _) (hs.outer _) ht (hx.outer _))
    (strict_spec c f rep (hr.outer _) (hb.outer _) (hh.outer _) ht (hi.outer _) (hj.outer _))

/-- Orient the comparison according to the descent. -/
theorem improves_spec (high : Bool)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) (hj : Reads u a z s b col j.val) :
    letI := (T).leafMetric
    Reads u a z s b (improves high r base height x row col)
      (if (if high then (A).count st.rows h p i < (A).count st.rows h p j
        else (A).count st.rows h p j < (A).count st.rows h p i) then 1 else 0) := by
  let _ := (T).leafMetric
  cases high
  · exact strict_spec c f rep hr hb hh hx hj hi
  · exact strict_spec c f rep hr hb hh hx hi hj

/-- Read the extremality predicate without requiring a unique extremum. -/
theorem extreme_spec (high : Bool)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hd : Reads u a z s b rows d) (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) :
    letI := (T).leafMetric
    Reads u a z s b (extreme high r base rows height x row)
      (if Levels.Extreme high ((A).count st.rows h p) i then 1 else 0) := by
  let _ := (T).leafMetric
  let _ := order e
  unfold extreme Levels.Extreme
  refine ArrayFirst.all_spec (α := Fin d) _ hd f.height f.one ?_
  intro k
  have test := improves_spec c f rep high (j := k) (hr.outer k.val) (hb.outer _)
    (hh.outer _) (hx.outer _) (hi.outer _) (col := idx) ⟨trivial, rfl⟩
  refine ⟨⟨test.ok, Nat.zero_le _, fun _ ↦ f.one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if (improves high r.outer base.outer height.outer x.outer row.outer idx).eval
    u a (z, k.val) ≤ 0 then 1 else 0) = _
  rw [test.eval]
  cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

/-- First improving row in prepare, or the current row if none improves. -/
theorem better_spec (high : Bool)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hd : Reads u a z s b rows d) (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val)
    (hi : Reads u a z s b row i.val) :
    letI := (T).leafMetric
    Reads u a z s b (better high r base rows height x row)
      (first i fun k ↦ if high then (A).count st.rows h p i < (A).count st.rows h p k
        else (A).count st.rows h p k < (A).count st.rows h p i).val := by
  let _ := (T).leafMetric
  let _ := order e
  unfold better
  refine ArrayFirst.first_spec i _ hd f.height hi ?_
  intro k
  exact improves_spec c f rep high (j := k) (hr.outer _) (hb.outer _)
    (hh.outer _) (hx.outer _) (hi.outer _) ⟨trivial, rfl⟩

/-- The initial choice retains the exact membership tests used by start. -/
theorem initial_spec (high : Bool) (sample : Fin d)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hd : Reads u a z s b rows d) (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val) :
    letI := (T).leafMetric
    Reads u a z s b (initial high r base rows height x)
      (first (zeroRow sample) fun k ↦ k ∈ univ ∧ ∀ l ∈ univ,
        if high then (A).count st.rows h p l ≤ (A).count st.rows h p k
        else (A).count st.rows h p k ≤ (A).count st.rows h p l).val := by
  let _ := (T).leafMetric
  let _ := order e
  unfold initial
  simp only [mem_univ, true_and, forall_const]
  refine ArrayFirst.first_spec (zeroRow sample) (Levels.Extreme high ((A).count st.rows h p))
    hd f.height ⟨Nat.zero_le _, rfl⟩ ?_
  intro k
  exact extreme_spec c f rep high (i := k) (hr.outer _) (hb.outer _)
    (hd.outer _) (hh.outer _) (hx.outer _) ⟨trivial, rfl⟩

/-- Read both extrema in the same state, even if no row satisfies both. -/
theorem crossing_spec (sample : Fin d)
    (hr : Reads u a z s b r run.val) (hb : Reads u a z s b base rb)
    (hd : Reads u a z s b rows d) (hh : Reads u a z s b height h)
    (hx : Reads u a z s b x (e.symm p).val) (hy : Reads u a z s b y (e.symm q).val) :
    letI := (T).leafMetric
    Reads u a z s b (crossing r base rows height x y)
      (first (zeroRow sample) fun k ↦ Levels.Extreme true ((A).count st.rows h p) k ∧
        Levels.Extreme false ((A).count st.rows h q) k).val := by
  let _ := (T).leafMetric
  let _ := order e
  unfold crossing
  refine ArrayFirst.first_spec (zeroRow sample) _ hd f.height ⟨Nat.zero_le _, rfl⟩ ?_
  intro k
  exact both_spec
    (extreme_spec c f rep true (i := k) (hr.outer _) (hb.outer _)
      (hd.outer _) (hh.outer _) (hx.outer _) ⟨trivial, rfl⟩)
    (extreme_spec c f rep false (i := k) (hr.outer _) (hb.outer _)
      (hd.outer _) (hh.outer _) (hy.outer _) ⟨trivial, rfl⟩)

end OnlineMetricMatching.PathAllocation.ArrayEnsembleScans
