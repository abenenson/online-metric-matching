module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCode

/-!
# Reading totals on padded arrays

`SlotCode.total` and `SlotCode.totalN` scan the physical layout. Only the
activation test needs to run at every address. Summands and individual
fields have read obligations only at keys of the logical index type.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays.SlotCode

open ArraySites (Reads)
open Expr (lit idx ifLE)

variable {Γ : Scope}

/-- Sum a real field using the activation test in the indexed scope. -/
def total (C : SlotCode Γ) (C' : SlotCode Γ.indexed) (term : Expr Γ.indexed ℝ) :
    Expr Γ ℝ := Expr.sumSlots C.size (C'.active idx) term

/-- Sum a natural field using the activation test in the indexed scope. -/
def totalN (C : SlotCode Γ) (C' : SlotCode Γ.indexed) (term : Expr Γ.indexed ℕ) :
    Expr Γ ℕ := Expr.sumNSlots C.size (C'.active idx) term

/-- Count occupied slots in the real bank. -/
def cardR (C : SlotCode Γ) (C' : SlotCode Γ.indexed) : Expr Γ ℝ :=
  C.total C' (lit 1).cast

/-- Read a field at an occupied address and return zero everywhere else. -/
def guarded (C : SlotCode Γ) (i : Expr Γ ℕ) (field : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE (C.padded i) (lit 0) (lit 0).cast field

namespace Spec
variable {A : Type} {S : Slots A} {C : SlotCode Γ} {C' : SlotCode Γ.indexed}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- No field access is needed at a hole, even outside the allocated range. -/
theorem guarded (h : C.Spec S u a z s b) {i : Expr Γ ℕ} {j : ℕ}
    {field : Expr Γ ℝ} (hi : Reads u a z s b i j) (f : A → ℝ)
    (body : ∀ x, S.key x = j → Reads u a z s b field (f x)) :
    Reads u a z s b (C.guarded i field) (Function.extend S.key f (fun _ ↦ 0) j) := by
  classical
  have test := h.padded hi
  have hit : ¬ (C.padded i).eval u a z ≤ 0 ↔ ∃ x, S.key x = j := by
    rw [test.eval]
    split <;> simp_all
  constructor
  · refine ⟨test.ok, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩, fun pos ↦ ?_⟩
    obtain ⟨x, hx⟩ := hit.mp pos
    exact (body x hx).ok
  · change (if (C.padded i).eval u a z ≤ 0 then (↑(0 : ℕ) : ℝ) else field.eval u a z) = _
    split
    · next hz =>
      have miss := mt hit.mpr (not_not.mpr hz)
      rw [Function.extend_apply' _ _ _ miss, Nat.cast_zero]
    · next pos =>
      obtain ⟨x, rfl⟩ := hit.mp pos
      rw [S.injective.extend_apply]
      exact (body x rfl).eval

variable [Fintype A] (h : C.Spec S u a z s b)
    (hidx : ∀ j < S.size, C'.Spec S u a (z, j) s b)

include h hidx

/-- The body reads the logical field on typed indices alone. -/
theorem total {term : Expr Γ.indexed ℝ} (f : A → ℝ)
    (body : ∀ x, Reads u a (z, S.key x) s b term (f x)) :
    Reads u a z s b (C.total C' term) (∑ x, f x) := by
  have test := fun j hj ↦ (hidx j hj).active_iff (i := idx) ⟨trivial, rfl⟩ hj
  exact ⟨Expr.sumSlots_ok S h.size.ok h.size.eval h.bound
      (fun j hj ↦ ((hidx j hj).active (i := idx) ⟨trivial, rfl⟩ hj).ok)
      test (fun x ↦ (body x).ok),
    Expr.sumSlots_eval S f h.size.eval test (fun x ↦ (body x).eval)⟩

/-- Only the individual natural summands need a bound. -/
theorem totalN {term : Expr Γ.indexed ℕ} (f : A → ℕ)
    (body : ∀ x, Reads u a (z, S.key x) s b term (f x)) (bound : ∀ x, f x ≤ b) :
    Reads u a z s b (C.totalN C' term) (∑ x, f x) := by
  have test := fun j hj ↦ (hidx j hj).active_iff (i := idx) ⟨trivial, rfl⟩ hj
  exact ⟨Expr.sumNSlots_ok S h.size.ok h.size.eval h.bound
      (fun j hj ↦ ((hidx j hj).active (i := idx) ⟨trivial, rfl⟩ hj).ok)
      test (fun x ↦ ⟨(body x).ok, (body x).eval.trans_le (bound x)⟩),
    Expr.sumNSlots_eval S f h.size.eval test (fun x ↦ (body x).eval)⟩

/-- Padding contributes nothing to the cardinal. -/
theorem cardR (one : 1 ≤ b) :
    Reads u a z s b (C.cardR C') (Fintype.card A : ℝ) := by
  have r := h.total hidx (term := (lit 1).cast) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ ⟨⟨one, trivial⟩, Nat.cast_one⟩)
  simpa [SlotCode.cardR] using r

end Spec
end OnlineMetricMatching.PathAllocation.LocalArrays.SlotCode
