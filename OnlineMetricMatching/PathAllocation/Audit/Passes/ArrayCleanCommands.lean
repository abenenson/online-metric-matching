module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayTableHeights
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCheckedFill

/-!
# Composing checks for array commands

A `CleanCmd` has a polynomial write bound and only writes reals directly to
even slots. Its `checked` rule applies to any basic policy. Real table updates
retain the polynomial bound, with the table checks still due at execution.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open LocalArrays

/-- An even direct destination never triggers the odd table check. -/
theorem Watch.basic_tables (L : ℕ) : Watch.Basic (Heights.tables L) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    fun _ _ i _ h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul i) h).elim⟩

namespace LocalArrays

variable {c d : Stmt} {Q : ScalarChecks} {u : Input} {a : Mem}
  {α : Type} [Bank α] [ValueHeight α] {x : Expr Scope.empty α}
  {base count value idx : Expr Scope.empty ℕ} {s i : ℕ}

/-- Apply a basic policy to the entire executed path. -/
theorem Direct.checked (hc : Direct c) (basic : Watch.Basic Q) : c.checks Q u a :=
  hc.checks (basic.nat u) (basic.real u) (basic.branch u) (basic.loop u)

/-- The direct component works at every placement, even below the height frontier. -/
theorem Clean.tests (hx : Clean s x) (basic : Watch.Basic Q) : Watch.Tests Q u x :=
  fun _ t ↦ (hx.direct () t).checked basic

/-- The traversal counter is a named natural scalar. -/
theorem Clean.addrOffset (hb : Clean s base) (hi : i < s) : Clean s (base.offset i) :=
  hb.add (Clean.scalar hi)

/-- Joint height and destination certificate for a statement. -/
structure CleanCmd (c : Stmt) : Prop where
  regular : Regular c
  direct : Direct c

namespace CleanCmd

theorem checked (hc : CleanCmd c) (basic : Watch.Basic Q) : c.checks Q u a :=
  hc.direct.checked basic

theorem setN {dst : Addr} {e : N} : CleanCmd (.setN dst e) :=
  ⟨Regular.setN dst e, Direct.setN⟩

theorem seq (hc : CleanCmd c) (hd : CleanCmd d) : CleanCmd (.seq c d) :=
  ⟨hc.regular.seq hd.regular, hc.direct.seq hd.direct⟩

theorem branch {g : Guard} (hc : CleanCmd c) (hd : CleanCmd d) :
    CleanCmd (.branch g c d) :=
  ⟨Regular.branch g hc.regular hd.regular, hc.direct.branch hd.direct⟩

theorem loop {j : ℕ} (hc : CleanCmd c) : CleanCmd (.loop j c) :=
  ⟨Regular.loop j hc.regular, hc.direct.loop⟩

/-- Named inputs stay below the first scratch slot. -/
theorem code (hx : Clean s x) : CleanCmd (x.code () s) :=
  ⟨Regular.code hx.tame, hx.direct () s⟩

theorem assign [DirectCopy α] (hx : Clean s x) (i : ℕ) : CleanCmd (x.assign s i) :=
  ⟨Regular.assign hx.tame i, hx.direct.assign⟩

/-- Compute a shared natural once and use its scalar certificate in the continuation. -/
theorem share (hv : Clean s value) (hi : i < s)
    (body : Clean s (Expr.scalar (Γ := Scope.empty) ℕ i) → CleanCmd c) :
    CleanCmd (.seq (value.assign s i) c) :=
  (assign hv i).seq (body (Clean.scalar hi))

theorem traverse (hc : Clean s count) (i : ℕ) (body : CleanCmd c) :
    CleanCmd (count.traverse s i c) :=
  ⟨Regular.traverse hc.tame i body.regular, hc.direct.traverse body.direct⟩

theorem store (hv : Clean s value) (hj : Clean s idx) : CleanCmd (value.store s idx) :=
  ⟨Regular.store hj.address.tame hv.tame, hv.direct.store hj.direct⟩

theorem fill (hb : Clean s base) (hc : Clean s count) (hv : Clean s value) (hi : i < s) :
    CleanCmd (Expr.fill base count value s i) :=
  traverse hc i (store hv (hb.addrOffset hi))

theorem copySlice {src : Expr Scope.empty ℕ} (hb : Clean s base) (hs : Clean s src)
    (hc : Clean s count) (hi : i < s) : CleanCmd (Expr.copySlice ℕ base src count s i) :=
  fill hb hc (Clean.table ℕ (hs.addrOffset hi)) hi

end CleanCmd

variable {z : Expr Scope.empty ℝ}

/-- For a real store the indirect write is covered by the table premise of regularity. -/
theorem Regular.storeReal (hz : Clean s z) (hj : Clean s idx) : Regular (z.store s idx) :=
  Regular.store hj.address.tame hz.tame

/-- Every iteration uses the same scratch frontier and named counter. -/
theorem Regular.fillReal (hb : Clean s base) (hc : Clean s count) (hz : Clean s z)
    (hi : i < s) : Regular (Expr.fill base count z s i) :=
  Regular.traverse hc.tame i (Regular.storeReal hz (hb.addrOffset hi))

end LocalArrays
end OnlineMetricMatching.PathAllocation
