module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayDirectCore

/-!
# Real destinations in expression code

The rules in `Expr.Direct` compose syntactically, including through both branches
of a comparison and all iterations of a fold. A real table store is different.
`Expr.Direct.store_prefix` separates its address and value computations from
the final indirect write.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Expr.Direct
variable {Γ : Scope} {α β : Type} [Bank α] [Bank β]

/-- A read copies into the scratch slot, independently of its source. -/
theorem readAt [DirectCopy α] (i : Γ.Loc → ℕ) (f : Mem → Γ.Val → α) (P : ℕ → Prop)
    (valid : ∀ {a : Mem} {v s p t m}, Ready (Γ := Γ) a v s p t m → P s →
      i p < t ∧ slot α m (i p) = f a v) :
    (Expr.readAt (Γ := Γ) i f P valid).Direct :=
  fun p t ↦ DirectCopy.copy (α := α) t (.direct (2*i p))

theorem scalar (α : Type) [Bank α] [DirectCopy α] (i : ℕ) :
    (Expr.scalar (Γ := Γ) α i).Direct :=
  fun _ t ↦ DirectCopy.copy (α := α) t (.direct (2*i))

theorem idx : (Expr.idx (Γ := Γ)).Direct :=
  fun _ _ ↦ LocalArrays.Direct.setN

theorem index (α : Type) [Bank α] : (Expr.index (Γ := Γ) α).Direct :=
  fun _ _ ↦ LocalArrays.Direct.setN

theorem acc (α : Type) [Bank α] [DirectCopy α] : (Expr.acc (Γ := Γ) α).Direct :=
  fun p t ↦ DirectCopy.copy (α := α) t (.direct (2*p.2.2))

theorem lift {x : Expr Γ α} (hx : x.Direct) (β : Type) [Bank β] :
    (x.lift β).Direct :=
  fun p t ↦ hx p.1 t

theorem outer {x : Expr Γ α} (hx : x.Direct) : x.outer.Direct :=
  fun p t ↦ hx p.1 t

theorem summand {x : Expr Γ.indexed α} (hx : x.Direct) : x.summand.Direct :=
  fun p t ↦ hx (p.1, p.2.1) t

theorem atom (e : N) (f : Input → ℕ) (P : ℕ → Prop)
    (val : ∀ u m, e.eval u m = f u) (valid : ∀ u m b, P b → e.Valid u b m) :
    (Expr.atom (Γ := Γ) e f P val valid).Direct :=
  fun _ _ ↦ LocalArrays.Direct.setN

theorem lit (i : ℕ) : (Expr.lit (Γ := Γ) i).Direct :=
  fun _ _ ↦ LocalArrays.Direct.setN

theorem k : (Expr.k (Γ := Γ)).Direct := fun _ _ ↦ LocalArrays.Direct.setN
theorem m : (Expr.m (Γ := Γ)).Direct := fun _ _ ↦ LocalArrays.Direct.setN
theorem n : (Expr.n (Γ := Γ)).Direct := fun _ _ ↦ LocalArrays.Direct.setN

variable {x y : Expr Γ ℕ}

theorem mapSlot (hx : x.Direct) (f : Input → ℕ → β) (P : Input → ℕ → ℕ → Prop)
    (c : ℕ → Stmt)
    (step : ∀ u b t a, 2*t ≤ b → P u (a.nat (2*t)) b →
      Result u b t (t+1) a (f u (a.nat (2*t))) (c t))
    (hc : ∀ t, LocalArrays.Direct (c t)) : (x.mapSlot f P c step).Direct :=
  fun p t ↦ (hx p t).seq (hc t)

theorem request (hx : x.Direct) : x.request.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setN

theorem succ (hx : x.Direct) : x.succ.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setN

theorem pred (hx : x.Direct) : x.pred.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setN

theorem cast (hx : x.Direct) : x.cast.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setR

theorem metric (hx : x.Direct) : x.metric.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setR

theorem cache (hx : x.Direct) : x.cache.Direct :=
  fun p t ↦ (hx p t).seq LocalArrays.Direct.setR

theorem pair {a : Expr Γ α} {b : Expr Γ β} (ha : a.Direct) (hb : b.Direct)
    (p : Γ.Loc) (t : ℕ) : LocalArrays.Direct (a.pair b p t) :=
  (ha p t).seq (hb p (t+1))

theorem bin (op : FieldOp) {a b : Expr Γ ℝ} (ha : a.Direct) (hb : b.Direct) :
    (Expr.bin op a b).Direct :=
  fun p t ↦ (ha.pair hb p t).seq LocalArrays.Direct.setR

theorem ifLE [LE α] [DecidableLE α] [Compare α] {a b : Expr Γ α} {yes no : Expr Γ β}
    (ha : a.Direct) (hb : b.Direct) (hy : yes.Direct) (hn : no.Direct) :
    (Expr.ifLE a b yes no).Direct :=
  fun p t ↦ (ha.pair hb p t).seq ((hy p t).branch (hn p t))

theorem readOdd (α : Type) [Bank α] [DirectCopy α] (hx : x.Direct) :
    (Expr.readOdd α x).Direct :=
  fun p t ↦ (hx p t).seq (DirectCopy.copy (α := α) t (.indirect (2*t)))

/-- A fold update copies the new accumulator back and advances a natural counter. -/
theorem update [DirectCopy α] {body : Expr (Γ.push α) α} (hb : body.Direct)
    (p : Γ.Loc) (t : ℕ) : LocalArrays.Direct (body.update p t) :=
  (hb (p, t+2, t) (t+3)).seq
    ((DirectCopy.copy (α := α) t (.direct (2*(t+3)))).seq LocalArrays.Direct.setN)

/-- The same loop argument works for both accumulator banks. -/
theorem fold [DirectCopy α] {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    (hx : x.Direct) (hs : seed.Direct) (hb : body.Direct) :
    (x.fold seed body).Direct :=
  fun p t ↦ (hs.pair hx p t).seq (LocalArrays.Direct.setN.seq (hb.update p t).loop)

/-- Changing the mathematical presentation of a fold leaves its code unchanged. -/
theorem iterate [DirectCopy α] {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    (hx : x.Direct) (hs : seed.Direct) (hb : body.Direct)
    (f : Input → Mem → Γ.Val → ℕ → α) (P : Input → Mem → Γ.Val → ℕ → ℕ → Prop)
    (init : ∀ u a v, seed.eval u a v = f u a v 0)
    (step : ∀ u a v j, body.eval u a (v, j, f u a v j) = f u a v (j+1))
    (valid : ∀ u a v s b, P u a v s b →
      seed.ok u a v s b ∧ x.ok u a v s b ∧ x.eval u a v ≤ b ∧
      ∀ j < x.eval u a v, body.ok u a (v, j, f u a v j) s b) :
    (x.iterate seed body f P init step valid).Direct :=
  hx.fold hs hb

theorem add (hx : x.Direct) (hy : y.Direct) : (x + y).Direct :=
  hy.fold hx (acc ℕ).succ

theorem sub (hx : x.Direct) (hy : y.Direct) : (x - y).Direct :=
  hy.fold hx (acc ℕ).pred

theorem mul (hx : x.Direct) (hy : y.Direct) : (x * y).Direct :=
  hy.fold (lit 0) ((acc ℕ).add (hx.lift ℕ))

theorem powN (hx : x.Direct) (hy : y.Direct) : (x.powN y).Direct :=
  hy.fold (lit 1) ((acc ℕ).mul (hx.lift ℕ))

theorem powR {a : Expr Γ ℝ} (ha : a.Direct) (hx : x.Direct) : (a.powR x).Direct :=
  hx.fold (lit 1).cast (bin .mul (acc ℝ) (ha.lift ℝ))

theorem ratio (a b d : ℕ) : (Expr.ratio (Γ := Γ) a b d).Direct :=
  bin .div (bin .sub (lit a).cast (lit b).cast) (lit d).cast

theorem sum {term : Expr Γ.indexed ℝ} (hx : x.Direct) (ht : term.Direct) :
    (x.sum term).Direct :=
  hx.fold (lit 0).cast (bin .add (acc ℝ) ht.summand)

theorem sumN {term : Expr Γ.indexed ℕ} (hx : x.Direct) (ht : term.Direct) :
    (x.sumN term).Direct :=
  hx.fold (lit 0) ((acc ℕ).add ht.summand)

theorem address (hx : x.Direct) : x.address.Direct :=
  (hx.add hx).succ

theorem table (α : Type) [Bank α] [DirectCopy α] (hx : x.Direct) :
    (Expr.table α x).Direct :=
  readOdd α hx.address

theorem tableSum (hx : x.Direct) (hy : y.Direct) : (x.tableSum y).Direct :=
  hy.sum (table ℝ (hx.outer.add idx))

section
variable [LE α] [DecidableLE α] [Compare α] {a b : Expr Γ α}

theorem smaller (ha : a.Direct) (hb : b.Direct) : (a.smaller b).Direct :=
  ifLE ha hb ha hb

theorem larger (ha : a.Direct) (hb : b.Direct) : (a.larger b).Direct :=
  ifLE ha hb hb ha

theorem indicator (ha : a.Direct) (hb : b.Direct) : (a.indicator b).Direct :=
  ifLE ha hb (lit 1) (lit 0)

end

theorem floorUpTo {a : Expr Γ ℝ} (ha : a.Direct) (hx : x.Direct) :
    (a.floorUpTo x).Direct :=
  hx.fold (lit 0) (ifLE (index ℕ).succ.cast (ha.lift ℕ) (index ℕ).succ (acc ℕ))

section
variable {count i z : Expr Scope.empty ℕ} {s j : ℕ}

/-- Assigning to a named scalar uses a direct destination in either bank. -/
theorem assign [DirectCopy α] {a : Expr Scope.empty α} (ha : a.Direct) :
    LocalArrays.Direct (a.assign s j) :=
  (ha () s).seq (DirectCopy.copy (α := α) j (.direct (2*s)))

theorem traverse {body : Stmt} (hc : count.Direct) (hb : LocalArrays.Direct body) :
    LocalArrays.Direct (count.traverse s j body) :=
  (hc () s).seq (LocalArrays.Direct.setN.seq (hb.seq LocalArrays.Direct.setN).loop)

/-- Everything up to the final table write, in either bank. -/
theorem store_prefix {a : Expr Scope.empty α} (ha : a.Direct) (hi : i.Direct) (s : ℕ) :
    LocalArrays.Direct (i.address.pair a () s) :=
  hi.address.pair ha () s

/-- The indirect natural write places no restriction on real destinations. -/
theorem store (hz : z.Direct) (hi : i.Direct) : LocalArrays.Direct (z.store s i) :=
  (hz.store_prefix hi s).seq LocalArrays.Direct.setN

/-- Fill a natural table with an arbitrary computed index and value at each step. -/
theorem fill (hc : count.Direct) (hz : z.Direct) (hi : i.Direct) :
    LocalArrays.Direct (count.traverse s j (z.store s i)) :=
  hc.traverse (hz.store hi)

/-- Expose the remaining real assignment explicitly, without certifying its destination. -/
theorem store_real {a : Expr Scope.empty ℝ} (ha : a.Direct) (hi : i.Direct) (s : ℕ) :
    ∃ c, LocalArrays.Direct c ∧ a.store s i =
      .seq c (.setR (.indirect (2*s)) (.read (.direct (2*(s+1))))) :=
  ⟨_, ha.store_prefix hi s, rfl⟩

end

end Expr.Direct

end OnlineMetricMatching.PathAllocation.LocalArrays
