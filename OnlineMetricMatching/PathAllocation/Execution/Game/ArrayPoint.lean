module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayPointWeights
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.AffineTests

/-!
# Reading a coordinate of a product point

`read` uses the layout of the requested fiber alone. Uniform coordinates
count its active columns. Mixed coordinates also normalize its weights.
A probe changes only the selected block, so equality of column numbers
matters only after equality of the row numbers has been established.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPoint

open LocalArrays
open ArraySites (Reads)
open Expr (lit ifLE)
open Updates (Point normalize)

variable {Γ : Scope} {B : Type} {I : B → Type}

/-- Which point to use when reading a coordinate. -/
inductive Mode (Γ : Scope) where
  | mixed (γ : Expr Γ ℝ)
  | uniform
  | probe (row col : Expr Γ ℕ)

/-- Carry the mode into a summand without changing its parameters. -/
def Mode.outer : Mode Γ → Mode Γ.indexed
  | .mixed γ => .mixed γ.outer
  | .uniform => .uniform
  | .probe r c => .probe r.outer c.outer

/-- Semantics of the parameters. A probe names a typed column of its own row. -/
inductive Mode.Spec [∀ j, Fintype (I j)] (P : Slots B) (F : ∀ j, Slots (I j)) (w : Point I)
    (u : Input) (a : Mem) (z : Γ.Val) (s b : ℕ) : Mode Γ → Point I → Prop where
  | mixed {γ : Expr Γ ℝ} {g : ℝ} (hg : Reads u a z s b γ g) :
      Spec P F w u a z s b (.mixed γ) (Planes.mix g (fun j ↦ normalize (w j)))
  | uniform : Spec P F w u a z s b .uniform (Planes.uniform I)
  | probe {r c : Expr Γ ℕ} {j : B} {i : I j}
      (hr : Reads u a z s b r (P.key j)) (hc : Reads u a z s b c ((F j).key i)) :
      Spec P F w u a z s b (.probe r c) (AffineTests.probe j i)

/-- Select between real fields by comparing natural keys in both directions. -/
def select (x y : Expr Γ ℕ) (yes no : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE x y (ifLE y x yes no) no

/-- Use the logical cardinal, which can be smaller than the physical length. -/
def uniform (C : SlotCode Γ) (C' : SlotCode Γ.indexed) : Expr Γ ℝ :=
  (lit 1).cast / C.cardR C'

/-- Read one coordinate using a pair of layouts for the requested fiber. -/
def read (mode : Mode Γ) (base stride row col : Expr Γ ℕ)
    (C : SlotCode Γ) (C' : SlotCode Γ.indexed) : Expr Γ ℝ :=
  match mode with
  | .mixed γ =>
    ((lit 1).cast - γ) * normalized base stride row col C C' + γ * uniform C C'
  | .uniform => uniform C C'
  | .probe r c =>
    select row r (select col c (lit 1).cast (lit 0).cast) (uniform C C')

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

private theorem select_spec {x y : Expr Γ ℕ} {yes no : Expr Γ ℝ} {m n : ℕ} {v t : ℝ}
    (hx : Reads u a z s b x m) (hy : Reads u a z s b y n)
    (hv : Reads u a z s b yes v) (ht : Reads u a z s b no t) :
    Reads u a z s b (select x y yes no) (if m = n then v else t) := by
  refine ⟨⟨hx.ok, hy.ok, fun _ ↦ ⟨hy.ok, hx.ok, fun _ ↦ hv.ok, fun _ ↦ ht.ok⟩,
    fun _ ↦ ht.ok⟩, ?_⟩
  change (if x.eval u a z ≤ y.eval u a z then
    (if y.eval u a z ≤ x.eval u a z then yes.eval u a z else no.eval u a z)
    else no.eval u a z) = _
  rw [hx.eval, hy.eval, hv.eval, ht.eval]
  split_ifs <;> first | rfl | omega

variable [∀ j, Fintype (I j)] {P : Slots B} {F : ∀ j, Slots (I j)} {w p : Point I}
  {mode : Mode Γ} {base stride row col : Expr Γ ℕ}
  {C : SlotCode Γ} {C' : SlotCode Γ.indexed} {j : B} {i : I j}

/-- The point stays fixed when a sum introduces a fresh index. -/
theorem Mode.Spec.outer (h : Mode.Spec P F w u a z s b mode p) (k : ℕ) :
    Mode.Spec P F w u a (z, k) s b mode.outer p := by
  cases h with
  | mixed hg => exact .mixed ⟨hg.ok, hg.eval⟩
  | uniform => exact .uniform
  | probe hr hc => exact .probe (hr.outer k) (hc.outer k)

variable [∀ j, Nonempty (I j)]
  (h : C.Spec (F j) u a z s b) (hidx : ∀ k < (F j).size, C'.Spec (F j) u a (z, k) s b)

include h hidx in
/-- The reciprocal of the real active count is safe on a nonempty fiber. -/
theorem uniform_spec (one : 1 ≤ b) (i : I j) :
    Reads u a z s b (uniform C C') (Planes.uniform I j i) := by
  have count := h.cardR hidx one
  refine ⟨⟨⟨one, trivial⟩, count.ok, fun _ ↦ ?_⟩, ?_⟩
  · rw [count.eval]
    positivity
  · change (↑(1 : ℕ) : ℝ) / (C.cardR C').eval u a z = _
    rw [Nat.cast_one, count.eval]
    rfl

include h hidx in
/-- Equality of physical rows identifies the fiber before its column keys are compared. -/
theorem probe_spec {r c : Expr Γ ℕ} {j₀ : B} {i₀ : I j₀} (one : 1 ≤ b)
    (hr : Reads u a z s b row (P.key j)) (hc : Reads u a z s b col ((F j).key i))
    (hr₀ : Reads u a z s b r (P.key j₀)) (hc₀ : Reads u a z s b c ((F j₀).key i₀)) :
    Reads u a z s b (select row r (select col c (lit 1).cast (lit 0).cast) (uniform C C'))
      (AffineTests.probe j₀ i₀ j i) := by
  classical
  have flag := select_spec hc hc₀
    (show Reads u a z s b (lit 1).cast (1 : ℝ) from ⟨⟨one, trivial⟩, Nat.cast_one⟩)
    (show Reads u a z s b (lit 0).cast (0 : ℝ) from ⟨⟨Nat.zero_le _, trivial⟩, Nat.cast_zero⟩)
  have result := select_spec hr hr₀ flag (uniform_spec h hidx one i)
  by_cases eq : j = j₀
  · subst j₀
    simpa [AffineTests.probe, (F j).injective.eq_iff] using result
  · rw [AffineTests.probe, Function.update_of_ne eq]
    simpa [P.injective.eq_iff, eq] using result

include h hidx in
/-- In any mode, reading the supplied typed keys returns the specified coordinate.
Only the requested row needs executable layout tests. -/
theorem read_spec {start W : ℕ} (hw : Weights P F w a start W b)
    (hm : Mode.Spec P F w u a z s b mode p) (hb : Reads u a z s b base start)
    (hs : Reads u a z s b stride W) (hr : Reads u a z s b row (P.key j))
    (hc : Reads u a z s b col ((F j).key i)) :
    Reads u a z s b (read mode base stride row col C C') (p j i) := by
  have one : 1 ≤ b := (Nat.le_add_left 1 _).trans hw.room
  cases hm with
  | uniform => exact uniform_spec h hidx one i
  | probe hr₀ hc₀ => exact probe_spec h hidx one hr hc hr₀ hc₀
  | @mixed γ g hg =>
    have hn := normalized_spec hw hb hs hr h hidx hc
    have hu := uniform_spec h hidx one i
    refine ⟨⟨⟨⟨⟨one, trivial⟩, hg.ok, by intro e; cases e⟩, hn.ok, by intro e; cases e⟩,
      ⟨hg.ok, hu.ok, by intro e; cases e⟩, by intro e; cases e⟩, ?_⟩
    change ((↑(1 : ℕ) : ℝ) - γ.eval u a z) * (normalized base stride row col C C').eval u a z +
      γ.eval u a z * (uniform C C').eval u a z = _
    rw [Nat.cast_one, hg.eval, hn.eval, hu.eval]
    rfl

end OnlineMetricMatching.PathAllocation.ArrayPoint
