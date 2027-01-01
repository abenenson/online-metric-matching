module

public import OnlineMetricMatching.Model

/-!
# A uniform online real RAM

As on a textbook real RAM, exact arithmetic and comparisons have unit cost at
unlimited precision. Doubling and subtracting reads the binary digits of a real
one comparison at a time. Repeated squaring produces enormous numbers in a few
steps.
We add ln, exp, uniform draws and distance queries. The machine has no
built-in real constants, a stricter convention than usual.
Polynomial time here means polynomially many operations on exact reals, not polynomially many bit operations.

A program is a fixed pair of finite commands. Both memory banks start at zero
except natural cell 0, loaded with k. Run setup once, even on an empty history.
On each arrival run response on the saved state and emit natural cell 0 as a
copy label. The k server copies have labels 0,…,k−1 and may share points.
Requests are arbitrary points of the metric. The program never sees the final length or a stop signal.

Instructions copy, load or store indirectly, clear a natural, increment,
decrement down to zero, convert a natural to a real, or use +, −, ×, / and
the extra operations above. There is no floor, rounding or conversion back to naturals.
A real may hold unbounded data, but each digit read is charged.
After t instructions natural values are at most k + t (see `Program.run_bounded` in `RunningTime/Bounds.lean`).
Direct addresses are fixed in the code. A branch compares two cells of one bank.
A loop takes its count from a natural cell on entry.

Count one tick per primitive, sequence dispatch, branch, loop entry and loop
iteration, and for loading k, receiving and emitting. Each includes a bounded
constant amount of memory access and control. The clock, draw cursor and query
quota are hidden. The tape has as many independent uniform [0,1] coordinates
as the time budget. Draws consume the next coordinate, clamped to [0,1].

Queries use two copy labels or the current request and one label, with at most
k current-request queries per arrival. No point identifier or metric table is
given. Invalid or over-quota queries, tape exhaustion, division by zero or a logarithm of a
nonpositive number fail. Success on every tape requires a legal rule on all
prefixes, assigning distinct copy labels without revising earlier assignments.

The v2 paper uses this machine in Theorem 2. See `PathAllocation.Statement`
for the guarantees, `PathAllocation.Cost` for Theorem 1 and
`PathAllocation.PolynomialTime` for the program and its two tape laws.

**v1 Theorem 1 (`EveryMetric.polynomialMatchingBound`).** One program works for every metric space
and placement of k ≥ 1 copies on histories of length at most k.
On every tape and history the total count, setup and all arrivals included, is at most A(k+1)^d.
For every fixed history of length at most k, expected cost is at most C K^(4/3) (1+ln K)^11 OPT,
where K = 10 + ln k. Cost sums request-to-assigned-copy distances, OPT minimizes
that sum over injections, and A, d and C are absolute constants.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime

/-- Destination first. For indirect access the pointer is in the natural bank. -/
inductive Op where
  | zero (d : ℕ)
  | succ (d a : ℕ)
  | pred (d a : ℕ)
  | copyN (d a : ℕ)
  | copyR (d a : ℕ)
  | cast (d a : ℕ)
  | log (d a : ℕ)
  | exp (d a : ℕ)
  | loadN (d a : ℕ)
  | loadR (d a : ℕ)
  | storeN (d a : ℕ)
  | storeR (d a : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | sites (d a b : ℕ)
  | request (d a : ℕ)
  | draw (d : ℕ)

inductive Test where
  | natLE (a b : ℕ)
  | realLE (a b : ℕ)

inductive Cmd where
  | op (o : Op)
  | seq (first second : Cmd)
  | branch (test : Test) (yes no : Cmd)
  | loop (count : ℕ) (body : Cmd)

structure Program where
  setup : Cmd
  respond : Cmd

structure State where
  nat : ℕ → ℕ
  real : ℕ → ℝ
  ticks : ℕ
  draws : ℕ
  remaining : ℕ

def State.tick (s : State) := { s with ticks := s.ticks + 1 }
def State.putN (s : State) (d x : ℕ) := { s with nat := Function.update s.nat d x }
def State.putR (s : State) (d : ℕ) (x : ℝ) := { s with real := Function.update s.real d x }

abbrev Tape (T : ℕ) := Fin T → ℝ

/-- Read-only ports, supplied by the driver. They are never program data. -/
structure Ports (k T : ℕ) where
  sites : Fin k → Fin k → ℝ
  current : Option (Fin k → ℝ)
  tape : Tape T

variable {k T : ℕ}

def Test.holds (s : State) : Test → Prop
  | .natLE a b => s.nat a ≤ s.nat b
  | .realLE a b => s.real a ≤ s.real b

/-- The caller charges dispatch. Only the two query instructions access the metric. -/
def Op.apply (p : Ports k T) (s : State) : Op → Option State
  | .zero d => some (s.putN d 0)
  | .succ d a => some (s.putN d (s.nat a + 1))
  | .pred d a => some (s.putN d (s.nat a - 1))
  | .copyN d a => some (s.putN d (s.nat a))
  | .copyR d a => some (s.putR d (s.real a))
  | .cast d a => some (s.putR d (s.nat a))
  | .loadN d a => some (s.putN d (s.nat (s.nat a)))
  | .loadR d a => some (s.putR d (s.real (s.nat a)))
  | .storeN d a => some (s.putN (s.nat d) (s.nat a))
  | .storeR d a => some (s.putR (s.nat d) (s.real a))
  | .add d a b => some (s.putR d (s.real a + s.real b))
  | .sub d a b => some (s.putR d (s.real a - s.real b))
  | .mul d a b => some (s.putR d (s.real a * s.real b))
  | .div d a b =>
    if s.real b = 0 then none else some (s.putR d (s.real a / s.real b))
  | .log d a => if 0 < s.real a then some (s.putR d (Real.log (s.real a))) else none
  | .exp d a => some (s.putR d (Real.exp (s.real a)))
  | .sites d a b =>
    if i : s.nat a < k then
      if j : s.nat b < k then some (s.putR d (p.sites ⟨_, i⟩ ⟨_, j⟩)) else none
    else none
  | .request d a => do
    let q ← p.current
    if i : s.nat a < k then
      if 0 < s.remaining then
        some { s.putR d (q ⟨_, i⟩) with remaining := s.remaining - 1 }
      else none
    else none
  | .draw d =>
    if i : s.draws < T then
      some { s.putR d (max 0 (min 1 (p.tape ⟨_, i⟩))) with draws := s.draws + 1 }
    else none

/-- One dispatch per iteration. Only the interpreter supplies the body. -/
def iterations (body : State → Option State) : ℕ → State → Option State
  | 0, s => some s
  | n + 1, s => (body s.tick).bind (iterations body n)

open scoped Classical in
def Cmd.run (p : Ports k T) : Cmd → State → Option State
  | .op o, s => o.apply p s.tick
  | .seq a b, s => (a.run p s.tick).bind (b.run p)
  | .branch t a b, s => if t.holds s then a.run p s.tick else b.run p s.tick
  | .loop i a, s => iterations (a.run p) (s.nat i) s.tick

end OnlineMetricMatching.RunningTime
