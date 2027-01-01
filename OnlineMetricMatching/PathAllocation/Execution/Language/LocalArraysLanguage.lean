module

public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Local array programs

`Stmt.run` is pure and total. The separate predicate `Stmt.Safe` excludes division
by zero and bounds all addresses and loop counts on the actual execution path.
The caller supplies the initial memory, with no assumptions about its contents.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM

/-- Input arrays are zero-based. Requests are in chronological order, and the
metric table has one row of length `m` per copy. -/
structure Input where
  k : ℕ
  m : ℕ
  n : ℕ
  request : ℕ → ℕ
  metric : ℕ → ℝ
  cache : ℕ → ℝ

/-- Both logical banks start at offset zero from the scratch pointer. -/
structure Mem where
  nat : ℕ → ℕ
  real : ℕ → ℝ

def Mem.putN (a : Mem) (i x : ℕ) : Mem := {a with nat := Function.update a.nat i x}
def Mem.putR (a : Mem) (i : ℕ) (x : ℝ) : Mem := {a with real := Function.update a.real i x}

/-- An indirect address reads the offset from a logical natural cell. -/
inductive Addr where
  | direct (i : ℕ)
  | indirect (i : ℕ)

def Addr.get (a : Mem) : Addr → ℕ
  | .direct i => i
  | .indirect i => a.nat i

def Addr.Valid (b : ℕ) (a : Mem) : Addr → Prop
  | .direct i => i ≤ b
  | .indirect i => i ≤ b ∧ a.nat i ≤ b

/-- Natural expressions. The argument of `request` holds the chronological index. -/
inductive N where
  | lit (v : ℕ)
  | read (src : Addr)
  | succ (i : ℕ)
  | pred (i : ℕ)
  | size | copies | rows
  | request (i : ℕ)

def N.eval (u : Input) (a : Mem) : N → ℕ
  | .lit v => v
  | .read src => a.nat (src.get a)
  | .succ i => a.nat i + 1
  | .pred i => a.nat i - 1
  | .size => u.k
  | .copies => u.m
  | .rows => u.n
  | .request i => u.request (a.nat i)

def N.Valid (u : Input) (b : ℕ) (a : Mem) : N → Prop
  | .lit v => v ≤ b
  | .read src => src.Valid b a
  | .succ i | .pred i => i ≤ b
  | .size | .copies | .rows => True
  | .request i => i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < u.n

inductive FieldOp where
  | add | sub | mul | div

def FieldOp.eval (x y : ℝ) : FieldOp → ℝ
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

/-- The metric and cache arguments name logical registers holding flat indices. -/
inductive R where
  | read (src : Addr)
  | cast (i : ℕ)
  | bin (op : FieldOp) (i j : ℕ)
  | metric (i : ℕ)
  | cache (i : ℕ)

def R.eval (u : Input) (a : Mem) : R → ℝ
  | .read src => a.real (src.get a)
  | .cast i => a.nat i
  | .bin op i j => op.eval (a.real i) (a.real j)
  | .metric i => u.metric (a.nat i)
  | .cache i => u.cache (a.nat i)

def R.Valid (u : Input) (b : ℕ) (a : Mem) : R → Prop
  | .read src => src.Valid b a
  | .cast i => i ≤ b
  | .bin op i j => i ≤ b ∧ j ≤ b ∧ (op = .div → a.real j ≠ 0)
  | .metric i => i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < u.m * u.m
  | .cache i => i ≤ b ∧ a.nat i ≤ b ∧ a.nat i < (u.k + 1) ^ 29

inductive Guard where
  | natLE (i j : ℕ)
  | realLE (i j : ℕ)

def Guard.holds (a : Mem) : Guard → Prop
  | .natLE i j => a.nat i ≤ a.nat j
  | .realLE i j => a.real i ≤ a.real j

def Guard.Valid (b : ℕ) : Guard → Prop
  | .natLE i j | .realLE i j => i ≤ b ∧ j ≤ b

/-- Programs contain only fixed scalar indices. Both assignment operands use
the old memory. The loop count is taken once, even if the body overwrites it. -/
inductive Stmt where
  | setN (dst : Addr) (e : N)
  | setR (dst : Addr) (e : R)
  | seq (first second : Stmt)
  | branch (test : Guard) (yes no : Stmt)
  | loop (count : ℕ) (body : Stmt)

open scoped Classical in
def Stmt.run (u : Input) : Stmt → Mem → Mem
  | .setN d e, a => a.putN (d.get a) (e.eval u a)
  | .setR d e, a => a.putR (d.get a) (e.eval u a)
  | .seq c d, a => d.run u (c.run u a)
  | .branch g c d, a => if g.holds a then c.run u a else d.run u a
  | .loop i c, a => (c.run u)^[a.nat i] a

/-- A bound on indices, literals and iteration counts. Copying, comparing or
casting a natural does not require a bound on its value. -/
def Stmt.Safe (u : Input) (b : ℕ) : Stmt → Mem → Prop
  | .setN d e, a => d.Valid b a ∧ e.Valid u b a
  | .setR d e, a => d.Valid b a ∧ e.Valid u b a
  | .seq c d, a => c.Safe u b a ∧ d.Safe u b (c.run u a)
  | .branch g c d, a =>
    g.Valid b ∧ (g.holds a → c.Safe u b a) ∧ (¬g.holds a → d.Safe u b a)
  | .loop i c, a =>
    i ≤ b ∧ a.nat i ≤ b ∧ ∀ j < a.nat i, c.Safe u b ((c.run u)^[j] a)

/-- A bounded scan needs only a mathematical invariant and a one-step proof. -/
theorem loop_invariant {u : Input} {b i : ℕ} {a : Mem} {c : Stmt}
    (I : ℕ → Mem → Prop) (hi : i ≤ b) (hn : a.nat i ≤ b) (init : I 0 a)
    (step : ∀ j < a.nat i, ∀ m, I j m → c.Safe u b m ∧ I (j + 1) (c.run u m)) :
    (Stmt.loop i c).Safe u b a ∧ I (a.nat i) ((Stmt.loop i c).run u a) := by
  have inv (j) (hj : j ≤ a.nat i) : I j ((c.run u)^[j] a) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step j hj _ (ih (by omega))).2
  rw [Stmt.Safe, Stmt.run]
  exact ⟨⟨hi, hn, fun j hj ↦ (step j hj _ (inv j hj.le)).1⟩, inv _ le_rfl⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
