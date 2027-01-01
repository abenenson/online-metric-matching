module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayCleanExpr
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayPoint

/-!
# Code certificates for padded layouts and point reads

`SlotCode.Clean` tests occupancy on any clean address. A sum uses the length in
the ambient scope and the test in the indexed scope. `Clean.read` combines
these two certificates with the parameters carried by the point mode.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open LocalArrays

variable {Γ : Scope} [ScopeHeight Γ] {s : ℕ}

namespace LocalArrays

/-- The length is clean and the occupancy test preserves clean addresses. -/
structure SlotCode.Clean (s : ℕ) (C : SlotCode Γ) : Prop where
  size : LocalArrays.Clean s C.size
  active : ∀ {i : Expr Γ ℕ}, LocalArrays.Clean s i → LocalArrays.Clean s (C.active i)

namespace Clean

variable {i stride : Expr Γ ℕ} {act : Expr Γ.indexed ℕ}

theorem head (hi : Clean s i) (hw : Clean s stride) : Clean s (i.head stride) := hi.divN hw

theorem tail (hi : Clean s i) (hw : Clean s stride) : Clean s (i.tail stride) := hi.modN hw

theorem sumSlots {term : Expr Γ.indexed ℝ} (hi : Clean s i) (ha : Clean s act)
    (ht : Clean s term) : Clean s (i.sumSlots act term) :=
  hi.sum (ha.ifLE (lit 0) (lit 0).cast ht)

theorem sumNSlots {term : Expr Γ.indexed ℕ} (hi : Clean s i) (ha : Clean s act)
    (ht : Clean s term) : Clean s (i.sumNSlots act term) :=
  hi.sumN (ha.ifLE (lit 0) (lit 0) ht)

end Clean

variable {C D : SlotCode Γ} {C' : SlotCode Γ.indexed}

namespace SlotCode.Clean

open LocalArrays.Clean (lit idx)

theorem dense {x : Expr Γ ℕ} (hx : LocalArrays.Clean s x) : Clean s (SlotCode.dense x) :=
  ⟨hx, fun _ ↦ lit 1⟩

/-- A restriction keeps the length and supplies a new membership test. -/
theorem restrict (h : Clean s C) {test : Expr Γ ℕ → Expr Γ ℕ}
    (ht : ∀ {i}, LocalArrays.Clean s i → LocalArrays.Clean s (test i)) :
    Clean s { C with active := test } :=
  ⟨h.size, ht⟩

theorem option (h : Clean s C) : Clean s C.option :=
  ⟨h.size.succ, fun hi ↦ hi.ifLE (lit 0) (lit 1) (h.active hi.pred)⟩

theorem sum (h : Clean s C) (g : Clean s D) : Clean s (C.sum D) :=
  ⟨h.size.add g.size, fun hi ↦ h.size.ifLE hi (g.active (hi.sub h.size)) (h.active hi)⟩

theorem padded (h : Clean s C) {i : Expr Γ ℕ} (hi : LocalArrays.Clean s i) :
    LocalArrays.Clean s (C.padded i) :=
  h.size.ifLE hi (lit 0) (h.active hi)

/-- Decode a clean row before asking the family for its local test. -/
theorem sigma (h : Clean s C) {F : Expr Γ ℕ → SlotCode Γ} {stride : Expr Γ ℕ}
    (hf : ∀ {i}, LocalArrays.Clean s i → Clean s (F i))
    (hw : LocalArrays.Clean s stride) : Clean s (C.sigma F stride) where
  size := h.size.mul hw
  active hi := (h.active (hi.head hw)).ifLE (lit 0) (lit 0)
    ((hf (hi.head hw)).padded (hi.tail hw))

theorem prod (h : Clean s C) (g : Clean s D) : Clean s (C.prod D) :=
  h.sigma (F := fun _ ↦ D) (fun _ ↦ g) g.size

theorem guarded (h : Clean s C) {i : Expr Γ ℕ} {field : Expr Γ ℝ}
    (hi : LocalArrays.Clean s i) (hf : LocalArrays.Clean s field) :
    LocalArrays.Clean s (C.guarded i field) :=
  (h.padded hi).ifLE (lit 0) (lit 0).cast hf

theorem total (h : Clean s C) (g : Clean s C') {term : Expr Γ.indexed ℝ}
    (ht : LocalArrays.Clean s term) : LocalArrays.Clean s (C.total C' term) :=
  h.size.sumSlots (g.active idx) ht

theorem totalN (h : Clean s C) (g : Clean s C') {term : Expr Γ.indexed ℕ}
    (ht : LocalArrays.Clean s term) : LocalArrays.Clean s (C.totalN C' term) :=
  h.size.sumNSlots (g.active idx) ht

theorem cardR (h : Clean s C) (g : Clean s C') : LocalArrays.Clean s (C.cardR C') :=
  h.total g (lit 1).cast

end SlotCode.Clean
end LocalArrays

namespace ArrayPoint.Mode

/-- Only the parameters of the selected mode need certificates. -/
inductive Clean (s : ℕ) : ArrayPoint.Mode Γ → Prop where
  | mixed {γ : Expr Γ ℝ} (hg : LocalArrays.Clean s γ) : Clean s (.mixed γ)
  | uniform : Clean s .uniform
  | probe {r c : Expr Γ ℕ} (hr : LocalArrays.Clean s r) (hc : LocalArrays.Clean s c) :
      Clean s (.probe r c)

/-- A mode can be used under a sum without reading the bound index. -/
theorem Clean.outer {mode : ArrayPoint.Mode Γ} (h : Clean s mode) : Clean s mode.outer := by
  cases h with
  | mixed hg => exact .mixed hg.outer
  | uniform => exact .uniform
  | probe hr hc => exact .probe hr.outer hc.outer

end ArrayPoint.Mode

namespace LocalArrays.Clean

variable {base stride row col : Expr Γ ℕ} {C : SlotCode Γ} {C' : SlotCode Γ.indexed}

theorem weight (hb : Clean s base) (hw : Clean s stride) (hr : Clean s row)
    (hc : Clean s col) : Clean s (ArrayPoint.weight base stride row col) :=
  table ℝ (hb.add ((hr.mul hw).add hc))

theorem weightTotal (hb : Clean s base) (hw : Clean s stride) (hr : Clean s row)
    (h : C.Clean s) (g : C'.Clean s) : Clean s (ArrayPoint.weightTotal base stride row C C') :=
  h.total g (weight hb.outer hw.outer hr.outer idx)

theorem normalized (hb : Clean s base) (hw : Clean s stride) (hr : Clean s row)
    (hc : Clean s col) (h : C.Clean s) (g : C'.Clean s) :
    Clean s (ArrayPoint.normalized base stride row col C C') :=
  (weight hb hw hr hc).div (weightTotal hb hw hr h g)

theorem select {yes no : Expr Γ ℝ} (hr : Clean s row) (hc : Clean s col)
    (hy : Clean s yes) (hn : Clean s no) : Clean s (ArrayPoint.select row col yes no) :=
  hr.ifLE hc (hc.ifLE hr hy hn) hn

theorem uniform (h : C.Clean s) (g : C'.Clean s) : Clean s (ArrayPoint.uniform C C') :=
  (lit 1).cast.div (h.cardR g)

/-- Certify the coordinate read in each of the three modes. -/
theorem read {mode : ArrayPoint.Mode Γ} (hm : mode.Clean s)
    (hb : Clean s base) (hw : Clean s stride) (hr : Clean s row) (hc : Clean s col)
    (h : C.Clean s) (g : C'.Clean s) : Clean s (ArrayPoint.read mode base stride row col C C') := by
  cases hm with
  | mixed hg =>
    exact (((lit 1).cast.subR hg).mulR (normalized hb hw hr hc h g)).addR
      (hg.mulR (uniform h g))
  | uniform => exact uniform h g
  | probe hr' hc' => exact select hr hr' (select hc hc' (lit 1).cast (lit 0).cast) (uniform h g)

end LocalArrays.Clean
end OnlineMetricMatching.PathAllocation
