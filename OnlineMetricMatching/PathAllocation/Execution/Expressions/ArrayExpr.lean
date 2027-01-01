module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprSums

/-!
# Compiling scalar formulas and table traversals

Use `Expr Scope.empty ℕ` and `Expr Scope.empty ℝ` at top level. Reserve s named
scalars at slots strictly below s. Apply `Expr.run_spec`, `Expr.assign_spec` or
`Expr.store_spec` with one common bound b on physical addresses, literals
and counts. The program depends on the expression and layout alone.

For a bounded traversal use `Expr.traverse_spec`. For a complete example
`Expr.tableSum_spec` writes the sum of an arbitrary slice to a scalar.
Real operations are exact. Bit bounds on casts, field results and the successive
accumulators of a fold are separate from the address and count bounds here.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- Both banks respect agreement outside a scratch region after simultaneous writes. -/
class Writable (α : Type) [Bank α] where
  preserve : ∀ {l h a m} (i : ℕ) (x : α), Frame l h a m →
    Frame l h (Bank.put a i x) (Bank.put m i x)

instance : Writable ℕ where
  preserve := by
    intro l h a m i x f j hj
    obtain ⟨hn, hr⟩ := f j hj
    refine ⟨?_, hr⟩
    change Function.update m.nat i x j = Function.update a.nat i x j
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e, Function.update_of_ne e, hn]

instance : Writable ℝ where
  preserve := by
    intro l h a m i x f j hj
    obtain ⟨hn, hr⟩ := f j hj
    refine ⟨hn, ?_⟩
    change Function.update m.real i x j = Function.update a.real i x j
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e, Function.update_of_ne e, hr]

namespace Expr
variable {α : Type} [Bank α] {u : Input} {a : Mem} {s b : ℕ}

/-- Start with arbitrary memory. Only the computed scratch interval may change. -/
theorem run_spec (x : Expr Scope.empty α) (ok : x.ok u a () s b)
    (room : 2*(s+x.extra) ≤ b) :
    Result u b s (s+x.extra+1) a (x.eval u a ()) (x.code () s) :=
  x.spec ⟨le_rfl, ⟨s, Frame.refl s s a⟩, trivial⟩ ok room

/-- Compute into named scalar i. -/
def assign (x : Expr Scope.empty α) (s i : ℕ) : Stmt :=
  .seq (x.code () s) (Bank.copy α (.direct (2*i)) (.direct (2*s)))

/-- Assignment agrees with the mathematical write on all cells outside scratch. -/
theorem assign_spec [Writable α] (x : Expr Scope.empty α) {i : ℕ} (hi : i < s)
    (ok : x.ok u a () s b) (room : 2*(s+x.extra) ≤ b) :
    (x.assign s i).Safe u b a ∧
    Frame s (s+x.extra+1) (Bank.put a (2*i) (x.eval u a ())) ((x.assign s i).run u a) := by
  have h := x.run_spec ok room
  rw [assign, Stmt.Safe, Stmt.run, Bank.run, Addr.get, Addr.get, ← h.value]
  exact ⟨⟨h.safe, Bank.safe (show 2*i ≤ b by omega) (show 2*s ≤ b by omega)⟩,
    Writable.preserve _ _ h.frame⟩

/-- Store the result at a computed table index. Both expressions see the old memory. -/
def store (x : Expr Scope.empty α) (s : ℕ) (i : Expr Scope.empty ℕ) : Stmt :=
  .seq (i.address.pair x () s) (Bank.copy α (.indirect (2*s)) (.direct (2*(s+1))))

/-- The dynamic write requires a bound on the encoded destination. -/
theorem store_spec [Writable α] (x : Expr Scope.empty α) (i : Expr Scope.empty ℕ)
    (hx : x.ok u a () s b) (hi : i.ok u a () s b) (addr : 2*i.eval u a ()+1 ≤ b)
    (room : 2*(s+i.address.space x) ≤ b) :
    (x.store s i).Safe u b a ∧
    Frame s (s+i.address.space x+1) (Bank.put a (2*i.eval u a ()+1) (x.eval u a ()))
      ((x.store s i).run u a) := by
  have ready : Ready (Γ := Scope.empty) a () s () s a :=
    ⟨le_rfl, ⟨s, Frame.refl s s a⟩, trivial⟩
  obtain ⟨safe, f, pos, val⟩ := i.address.pair_spec x ready ⟨hi, addr⟩ hx le_rfl room
  have eq : ((i.address.pair x () s).run u a).nat (2*s) = 2*i.eval u a ()+1 := pos
  have ht : 2*(s+1) ≤ b := by unfold space at room; omega
  rw [store, Stmt.Safe, Stmt.run, Bank.run, Addr.get, Addr.get, eq, ← val]
  exact ⟨⟨safe, Bank.safe ⟨by omega, eq.trans_le addr⟩ ht⟩, Writable.preserve _ _ f⟩

/-- Store zero in a named index and traverse a fixed command with that index.
The loop captures the count before any body gets to reuse the scratch region. -/
def traverse (count : Expr Scope.empty ℕ) (s i : ℕ) (body : Stmt) : Stmt :=
  .seq (count.code () s) (.seq (.setN (.direct (2*i)) (.lit 0))
    (.loop (2*s) (.seq body (.setN (.direct (2*i)) (.succ (2*i))))))

/-- Invariant rule for a traversal. The body must preserve the index. It may
read and write tables, named scalars other than i and its own scratch region. -/
theorem traverse_spec (count : Expr Scope.empty ℕ) {i : ℕ} {body : Stmt}
    (hi : i < s) (ok : count.ok u a () s b) (len : count.eval u a () ≤ b)
    (room : 2*(s+count.extra) ≤ b) (I : ℕ → Mem → Prop)
    (init : ∀ m, Frame s (s+count.extra+1) a m → I 0 (m.putN (2*i) 0))
    (step : ∀ j < count.eval u a (), ∀ m, m.nat (2*i) = j → I j m →
      body.Safe u b m ∧ (body.run u m).nat (2*i) = j ∧
      I (j+1) ((body.run u m).putN (2*i) (j+1))) :
    (count.traverse s i body).Safe u b a ∧
      I (count.eval u a ()) ((count.traverse s i body).run u a) ∧
      ((count.traverse s i body).run u a).nat (2*i) = count.eval u a () := by
  have h := count.run_spec ok room
  have hb : 2*i ≤ b := by omega
  let w := (count.code () s).run u a
  let z := w.putN (2*i) 0
  have size : z.nat (2*s) = count.eval u a () :=
    (Function.update_of_ne (show 2*s ≠ 2*i by omega) 0 w.nat).trans h.value
  let J := fun (j : ℕ) (m : Mem) ↦ I j m ∧ m.nat (2*i) = j
  have start : J 0 z := ⟨init w h.frame, Function.update_self ..⟩
  let c := Stmt.seq body (.setN (.direct (2*i)) (.succ (2*i)))
  have advance : ∀ j < z.nat (2*s), ∀ m, J j m → c.Safe u b m ∧ J (j+1) (c.run u m) := by
    rintro j hj m ⟨inv, idx⟩
    obtain ⟨safe, keep, next⟩ := step j (hj.trans_eq size) m idx inv
    unfold c
    rw [Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run, N.eval, keep]
    exact ⟨⟨safe, hb, hb⟩, next, Function.update_self ..⟩
  obtain ⟨safe, finish⟩ := loop_invariant J (by omega) (size.trans_le len) start advance
  rw [size] at finish
  rw [traverse, Stmt.Safe, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run]
  exact ⟨⟨h.safe, ⟨hb, Nat.zero_le b⟩, safe⟩, finish⟩

/-- A contiguous real table slice starting at an arbitrary computed offset. -/
def tableSum {Γ : Scope} (base count : Expr Γ ℕ) : Expr Γ ℝ :=
  sum count (table ℝ (base.outer + idx))

/-- A reusable slice-sum program, including empty slices and computed offsets.
The bound on the last address can be supplied pointwise. -/
theorem tableSum_spec (base count : Expr Scope.empty ℕ) {i : ℕ} (hi : i < s)
    (hb : base.ok u a () s b) (hc : count.ok u a () s b) (len : count.eval u a () ≤ b)
    (addr : ∀ j < count.eval u a (), 2*(base.eval u a ()+j)+1 ≤ b)
    (room : 2*(s+(tableSum base count).extra) ≤ b) :
    ((tableSum base count).assign s i).Safe u b a ∧
    Frame s (s+(tableSum base count).extra+1)
      (a.putR (2*i) (∑ j ∈ Finset.range (count.eval u a ()), a.real (2*(base.eval u a ()+j)+1)))
      (((tableSum base count).assign s i).run u a) := by
  apply (tableSum base count).assign_spec hi _ room
  exact ⟨hc, len, fun j hj ↦ ⟨⟨hb, trivial, hj.le.trans len⟩, addr j hj⟩⟩

end Expr

/-- Local proof obligations for a later bit-cost analysis. For example, on a
real write, inspect the source instruction, its operands in m and the result
`e.eval u m`. No size assumption on unread cells is needed. -/
structure ScalarChecks where
  nat : Input → Mem → Addr → N → Prop
  real : Input → Mem → Addr → R → Prop
  branch : Input → Mem → Guard → Prop
  loop : Input → Mem → ℕ → Prop

/-- Check the individual operations of the generated statement, using the
pre-state of each operation. The loop callback gets the count address. -/
def Stmt.checks (P : ScalarChecks) (u : Input) : Stmt → Mem → Prop
  | .setN d e, m => P.nat u m d e
  | .setR d e, m => P.real u m d e
  | .seq c d, m => c.checks P u m ∧ d.checks P u (c.run u m)
  | .branch g c d, m => P.branch u m g ∧
      (g.holds m → c.checks P u m) ∧ (¬g.holds m → d.checks P u m)
  | .loop i c, m => P.loop u m i ∧ ∀ j < m.nat i, c.checks P u ((c.run u)^[j] m)

/-- The address and count policy already discharged by expression compilation. -/
def ScalarChecks.bounds (b : ℕ) : ScalarChecks where
  nat u m d e := d.Valid b m ∧ e.Valid u b m
  real u m d e := d.Valid b m ∧ e.Valid u b m
  branch _ _ g := g.Valid b
  loop _ m i := i ≤ b ∧ m.nat i ≤ b

/-- The operation checks follow precisely the same path as statement safety. -/
theorem Stmt.checks_bounds (c : Stmt) (u : Input) (b : ℕ) (m : Mem) :
    c.checks (.bounds b) u m ↔ c.Safe u b m := by
  induction c generalizing m with
  | setN | setR => rw [checks, Safe]; rfl
  | seq _ _ ih jh => simp only [checks, Safe, ih, jh]
  | branch _ _ _ ih jh =>
    simp only [checks, Safe, ih, jh]
    rfl
  | loop _ _ ih =>
    simp only [checks, Safe, ih]
    exact and_assoc

end OnlineMetricMatching.PathAllocation.LocalArrays
