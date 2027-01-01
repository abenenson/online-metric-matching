module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayDirect
public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArraySafeArithmetic

/-!
# Certificates for expression code

`Clean` combines a recoverable polynomial height bound with direct real writes.
Compose the rules on the expression itself, then project `.tame` or `.direct`
only at the command boundary. For example, `(Clean.table ℝ hi).powR hc`
handles a real base read at a computed table index and a variable exponent.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

variable {Γ : Scope} [ScopeHeight Γ] {α β : Type} [Bank α] [ValueHeight α]
  [Bank β] [ValueHeight β] {s : ℕ}

/-- Both certificates refer to the same code at every scratch placement. -/
structure Clean (s : ℕ) (x : Expr Γ α) : Prop where
  tame : CodeTame s x
  direct : x.Direct

namespace Clean

/-- Preserve both certificates when changing only the semantic specification. -/
theorem congr {a b : Expr Γ α} (ha : Clean s a)
    (eq : ∀ loc t, a.code loc t = b.code loc t) : Clean s b :=
  ⟨ha.tame.congr eq, fun loc t ↦ eq loc t ▸ ha.direct loc t⟩

/-- Initial real scalar values have no height bound. Named natural slots must
lie strictly below the scratch frontier. -/
theorem scalar {i : ℕ} (hi : i < s) : Clean s (Expr.scalar (Γ := Γ) ℕ i) :=
  ⟨CodeTame.scalar hi, Expr.Direct.scalar ℕ i⟩

theorem lit (i : ℕ) : Clean s (Expr.lit (Γ := Γ) i) :=
  ⟨CodeTame.lit i, Expr.Direct.lit i⟩

theorem k : Clean s (Expr.k (Γ := Γ)) := ⟨CodeTame.k, Expr.Direct.k⟩
theorem m : Clean s (Expr.m (Γ := Γ)) := ⟨CodeTame.m, Expr.Direct.m⟩
theorem n : Clean s (Expr.n (Γ := Γ)) := ⟨CodeTame.n, Expr.Direct.n⟩

theorem index (α : Type) [Bank α] [ValueHeight α] : Clean s (Expr.index (Γ := Γ) α) :=
  ⟨CodeTame.index α, Expr.Direct.index α⟩

theorem acc (α : Type) [Bank α] [ValueHeight α] [DirectCopy α] :
    Clean s (Expr.acc (Γ := Γ) α) :=
  ⟨CodeTame.acc α, Expr.Direct.acc α⟩

theorem idx : Clean s (Expr.idx (Γ := Γ)) := ⟨CodeTame.idx, Expr.Direct.idx⟩

theorem outer {a : Expr Γ α} (ha : Clean s a) : Clean s a.outer :=
  ⟨ha.tame.outer, ha.direct.outer⟩

theorem summand {a : Expr Γ.indexed α} (ha : Clean s a) : Clean s a.summand :=
  ⟨ha.tame.summand, ha.direct.summand⟩

theorem lift {a : Expr Γ α} (ha : Clean s a) (β : Type) [Bank β] [ValueHeight β] :
    Clean s (a.lift β) :=
  ⟨ha.tame.lift β, ha.direct.lift β⟩

variable {x y : Expr Γ ℕ} {z w : Expr Γ ℝ}

theorem request (hx : Clean s x) : Clean s x.request := ⟨hx.tame.request, hx.direct.request⟩
theorem metric (hx : Clean s x) : Clean s x.metric := ⟨hx.tame.metric, hx.direct.metric⟩
theorem cache (hx : Clean s x) : Clean s x.cache := ⟨hx.tame.cache, hx.direct.cache⟩
theorem cast (hx : Clean s x) : Clean s x.cast := ⟨hx.tame.cast, hx.direct.cast⟩
theorem succ (hx : Clean s x) : Clean s x.succ := ⟨hx.tame.succ, hx.direct.succ⟩
theorem pred (hx : Clean s x) : Clean s x.pred := ⟨hx.tame.pred, hx.direct.pred⟩

theorem bin (op : FieldOp) (hz : Clean s z) (hw : Clean s w) : Clean s (Expr.bin op z w) :=
  ⟨CodeTame.bin op hz.tame hw.tame, Expr.Direct.bin op hz.direct hw.direct⟩

section
variable [LE α] [DecidableLE α] [Expr.Compare α] {a b : Expr Γ α}

theorem ifLE {yes no : Expr Γ β} (ha : Clean s a) (hb : Clean s b)
    (hy : Clean s yes) (hn : Clean s no) : Clean s (Expr.ifLE a b yes no) :=
  ⟨CodeTame.ifLE ha.tame hb.tame hy.tame hn.tame, Expr.Direct.ifLE ha.direct hb.direct
    hy.direct hn.direct⟩

theorem smaller (ha : Clean s a) (hb : Clean s b) : Clean s (a.smaller b) :=
  ifLE ha hb ha hb

theorem larger (ha : Clean s a) (hb : Clean s b) : Clean s (a.larger b) :=
  ifLE ha hb hb ha

theorem indicator (ha : Clean s a) (hb : Clean s b) : Clean s (a.indicator b) :=
  ifLE ha hb (lit 1) (lit 0)

end

section
variable {count seed : Expr Γ ℕ} {body : Expr (Γ.push ℕ) ℕ}

/-- A natural accumulator can be used freely in its update. -/
theorem foldN (hc : Clean s count) (hs : Clean s seed) (hb : Clean s body) :
    Clean s (count.fold seed body) :=
  ⟨hc.tame.foldN hs.tame hb.tame, hc.direct.fold hs.direct hb.direct⟩

/-- An alternative closed form for the iteration leaves the code unchanged. -/
theorem iterateN {f : Input → Mem → Γ.Val → ℕ → ℕ} {P : Input → Mem → Γ.Val → ℕ → ℕ → Prop}
    {init : ∀ u a v, seed.eval u a v = f u a v 0}
    {step : ∀ u a v j, body.eval u a (v, j, f u a v j) = f u a v (j+1)}
    {valid : ∀ u a v s b, P u a v s b →
      seed.ok u a v s b ∧ count.ok u a v s b ∧ count.eval u a v ≤ b ∧
      ∀ j < count.eval u a v, body.ok u a (v, j, f u a v j) s b}
    (hc : Clean s count) (hs : Clean s seed) (hb : Clean s body) :
    Clean s (count.iterate seed body f P init step valid) :=
  ⟨hc.tame.iterateN hs.tame hb.tame, hc.direct.fold hs.direct hb.direct⟩

end

theorem add (hx : Clean s x) (hy : Clean s y) : Clean s (x + y) :=
  ⟨hx.tame.add hy.tame, hx.direct.add hy.direct⟩

theorem sub (hx : Clean s x) (hy : Clean s y) : Clean s (x - y) :=
  ⟨hx.tame.sub hy.tame, hx.direct.sub hy.direct⟩

theorem mul (hx : Clean s x) (hy : Clean s y) : Clean s (x * y) :=
  ⟨hx.tame.mul hy.tame, hx.direct.mul hy.direct⟩

theorem powN (hx : Clean s x) (hy : Clean s y) : Clean s (x.powN y) :=
  ⟨hx.tame.powN hy.tame, hx.direct.powN hy.direct⟩

theorem pow (hx : Clean s x) (d : ℕ) : Clean s (x ^ d) := hx.powN (lit d)

theorem address (hx : Clean s x) : Clean s x.address := ⟨hx.tame.address, hx.direct.address⟩

/-- Safety of the indirect copy checks the computed address at run time. -/
theorem table (α : Type) [Bank α] [ValueHeight α] [DirectCopy α] [ChecksIndirect α]
    (hx : Clean s x) : Clean s (Expr.table α x) :=
  ⟨CodeTame.table α hx.tame, Expr.Direct.table α hx.direct⟩

theorem sumN {term : Expr Γ.indexed ℕ} (hx : Clean s x) (ht : Clean s term) :
    Clean s (x.sumN term) :=
  ⟨hx.tame.sumN ht.tame, hx.direct.sumN ht.direct⟩

/-- The summand sees the index but cannot use the running total. -/
theorem sum {term : Expr Γ.indexed ℝ} (hx : Clean s x) (ht : Clean s term) :
    Clean s (x.sum term) :=
  ⟨hx.tame.sum ht.tame, hx.direct.sum ht.direct⟩

theorem tableSum (hx : Clean s x) (hy : Clean s y) : Clean s (x.tableSum y) :=
  hy.sum (table ℝ (hx.outer.add idx))

/-- Each iteration multiplies by the same independently computed base. -/
theorem powR (hz : Clean s z) (hx : Clean s x) : Clean s (z.powR x) :=
  ⟨hz.tame.powR hx.tame, hz.direct.powR hx.direct⟩

theorem addR (hz : Clean s z) (hw : Clean s w) : Clean s (z + w) := bin .add hz hw
theorem subR (hz : Clean s z) (hw : Clean s w) : Clean s (z - w) := bin .sub hz hw
theorem mulR (hz : Clean s z) (hw : Clean s w) : Clean s (z * w) := bin .mul hz hw
theorem div (hz : Clean s z) (hw : Clean s w) : Clean s (z / w) := bin .div hz hw
theorem powLitR (hz : Clean s z) (d : ℕ) : Clean s (z ^ d) := hz.powR (lit d)

theorem ratio (pos neg den : ℕ) : Clean s (Expr.ratio (Γ := Γ) pos neg den) :=
  ⟨CodeTame.ratio pos neg den, Expr.Direct.ratio pos neg den⟩

theorem floorUpTo (hz : Clean s z) (hx : Clean s x) : Clean s (z.floorUpTo x) :=
  ⟨hz.tame.floorUpTo hx.tame, hz.direct.floorUpTo hx.direct⟩

theorem ceilUpTo (hz : Clean s z) (hx : Clean s x) : Clean s (z.ceilUpTo x) :=
  hx.iterateN (lit 0) (ifLE (hz.lift ℕ) (index ℕ).cast (acc ℕ) (index ℕ).succ)

/-- The quotient and logarithm scans reuse the code of a natural fold. -/
theorem divN (hx : Clean s x) (hy : Clean s y) : Clean s (x.divN y) :=
  (hx.foldN (lit 0) (ifLE ((index ℕ).succ.cast.mulR (hy.lift ℕ).cast)
    (hx.lift ℕ).cast (index ℕ).succ (acc ℕ))).congr fun _ _ ↦ rfl

theorem modN (hx : Clean s x) (hy : Clean s y) : Clean s (x.modN y) :=
  hx.sub (hy.mul (hx.divN hy))

theorem ceilLog (d : ℕ) (hx : Clean s x) : Clean s (Expr.ceilLog d x) :=
  (hx.foldN (lit 0) (ifLE (hx.lift ℕ).cast ((lit d).cast.powR (index ℕ))
    (acc ℕ) (index ℕ).succ)).congr fun _ _ ↦ rfl

theorem width : Clean s (Expr.width (Γ := Γ)) := ((ceilLog 2 k).mul (lit 52)).succ

theorem topLevel : Clean s (Expr.topLevel (Γ := Γ)) := ceilLog 4 ((lit 2).mul (k.mul k))

end Clean

end OnlineMetricMatching.PathAllocation.LocalArrays
