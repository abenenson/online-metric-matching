module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric
public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkTrial
public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarker

/-!
# A fixed array program for the online marks

Slots 0, 1, 2 and 3 hold the level, arrival, saved cut and update index. All
expression scratch begins at slot 4. The two banks at odd addresses starting
at 17 hold the first pass answers and the running maxima. The flags begin
another k entries along the natural bank.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkProgram

open LocalArrays
open ArraySites (Reads)
open TwoPass

abbrev NatE := Expr Scope.empty ℕ
abbrev RealE := Expr Scope.empty ℝ

def level : NatE := .scalar ℕ 0
def time : NatE := .scalar ℕ 1
def cut : NatE := .scalar ℕ 2
def cursor : NatE := .scalar ℕ 3

variable {Γ : Scope}

/-- Index shared by answers and scales. -/
def row (i : Expr Γ ℕ) := Expr.lit 8 + i

/-- Index of a spending flag. -/
def flag (i : Expr Γ ℕ) := Expr.lit 8 + Expr.k + i

/-- Cost in the rounded metric, using the first pass copy number. -/
def cost (i : Expr Γ ℕ) := (ArrayMetric.requestCopy i (.table ℕ (row i))).cast

/-- Number of dyadic levels, including the last. -/
def count : NatE := (Expr.ceilLog 2 ((Expr.lit 2).mul ((Expr.k.mul Expr.k).mul Expr.k))).succ

/-- Reciprocal of the integer scale parameter. -/
def factor : RealE :=
  (Expr.lit 1).cast / (Expr.lit 10 + Expr.ceilLog 2 (Expr.k.mul Expr.k)).cast

/-- Radius for exponent three and threshold for exponent ten. -/
def scale (p : ℕ) : RealE := factor ^ p * (Expr.lit 2).cast.powR level

/-- One trial sees only the current snapshot. -/
def operands : ArrayMarkTrial.Operands Scope.empty where
  t := time
  r := scale 3
  d := scale 10
  current := cost time
  spent := .table ℕ (flag .idx)
  near := .indicator (ArrayMetric.requests .idx time.outer).cast (scale 3).outer
  cost := cost .idx

/-- Bind the trial's candidate index to the scalar at slot 3. -/
def atCursor (e : Expr Scope.empty.indexed ℕ) : NatE where
  eval u m _ := e.eval u m ((), m.nat 6)
  ok u m _ s b := 3 < s ∧ e.ok u m ((), m.nat 6) s b
  extra := e.extra
  code _ := e.code ((), 3)
  spec h ok := e.spec ⟨h.le, h.base, trivial, ok.1.trans_le h.le,
    h.base.choose_spec.keep ℕ ok.1⟩ ok.2

def oldFlag : NatE := .table ℕ (flag cursor)
def oldScore : RealE := .table ℝ (row time)

/-- A successful trial spends self and the available rows before the saved cut.
Each iteration reads only its own flag. -/
def newFlag : NatE :=
  .ifLE cut time
    (.ifLE time cursor (.lit 1)
      (.ifLE cursor.succ cut (.larger oldFlag (atCursor (ArrayMarkTrial.available operands)))
        oldFlag)) oldFlag

/-- Raise the maximum on success. -/
def raiseScore : RealE := .ifLE cut time (.larger oldScore (scale 10)) oldScore

/-- Apply the common decay and the positive floor. -/
def finishScore : RealE := .larger ((Expr.lit 1).cast / Expr.k.cast) (factor ^ 6 * oldScore)

def save : Stmt := (ArrayMarkTrial.chosen operands).assign 4 2
def flags (e : NatE) : Stmt := e.store 4 (flag cursor)
def scores (e : RealE) : Stmt := e.store 4 (row time)
def reset : Stmt := Expr.n.traverse 4 3 (flags (.lit 0))
def spend : Stmt := time.succ.traverse 4 3 (flags newFlag)
def arrival : Stmt := .seq save (.seq (scores raiseScore) spend)
def oneLevel : Stmt := .seq reset (Expr.n.traverse 4 1 arrival)
def sweep (e : RealE) : Stmt := Expr.n.traverse 4 1 (scores e)

/-- Complete chronological marker between the two passes. -/
def program : Stmt :=
  .seq (sweep (cost time)) (.seq (count.traverse 4 0 oneLevel) (sweep finishScore))

/-- Static scratch bound, independent of the input. -/
def scratchSize : ℕ :=
  (Expr.n (Γ := Scope.empty)).extra + time.succ.extra + count.extra +
    (ArrayMarkTrial.chosen operands).extra +
    (flag cursor).address.space (Expr.lit 0) + (flag cursor).address.space newFlag +
    (row time).address.space (cost time) + (row time).address.space raiseScore +
    (row time).address.space finishScore

/-- A single bound for physical addresses, loop counts and literals. -/
def budget (k : ℕ) : ℕ :=
  2 * (4 + scratchSize) + 32 + 4 * k + k * k + 2 * (k * k * k)

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add (.add (.const _) (.mul (.const 4) .input)) (.mul .input .input))
    (.mul (.const 2) (.mul (.mul .input .input) .input))

end OnlineMetricMatching.PathAllocation.ArrayMarkProgram
