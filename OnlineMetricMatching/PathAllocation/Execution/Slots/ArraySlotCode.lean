module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCodeBasic

/-!
# Testing row-major addresses

`SlotCode.sigma` uses the physical stride to find a row. Only an occupied
row has to supply a fiber layout. The column test rejects padding before
calling the fiber's own occupancy test. Ordinary products use constant fibers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open ArraySites (Reads)
open Expr (lit ifLE)
open scoped Classical

variable {Γ : Scope} {A B : Type} {P : A → Type} {W : ℕ}

/-- A key in a padded row determines its logical row and a key in that fiber. -/
theorem Slots.sigma_hit_iff (S : Slots A) (T : ∀ x, Slots (P x)) (hW : ∀ x, (T x).size ≤ W)
    (j : ℕ) : (∃ p, (S.sigma T W hW).key p = j) ↔
      ∃ x, S.key x = j / W ∧ ∃ y, (T x).key y = j % W := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    have col := ((T x).bounded y).trans_le (hW x)
    exact ⟨x, (Slots.row_div _ col).symm, y, (Slots.row_mod _ col).symm⟩
  · rintro ⟨x, hx, y, hy⟩
    refine ⟨⟨x, y⟩, ?_⟩
    change S.key x * W + (T x).key y = j
    rw [hx, hy, Nat.div_add_mod']

namespace SlotCode

/-- Extend the active test by zero past the end of the allocation. -/
def padded (C : SlotCode Γ) (i : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE C.size i (lit 0) (C.active i)

/-- Use the head address to select a row and the remainder to test a column. -/
def sigma (C : SlotCode Γ) (F : Expr Γ ℕ → SlotCode Γ) (stride : Expr Γ ℕ) :
    SlotCode Γ where
  size := C.size.mul stride
  active i :=
    let row := i.head stride
    ifLE (C.active row) (lit 0) (lit 0) ((F row).padded (i.tail stride))

/-- A rectangular product has the same column layout for every row. -/
def prod (C D : SlotCode Γ) : SlotCode Γ := C.sigma (fun _ ↦ D) D.size

namespace Spec

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {C D : SlotCode Γ} {S : Slots A} {T : ∀ x, Slots (P x)}

/-- The extended test is safe at any readable address and rejects out-of-range ones. -/
theorem padded (h : C.Spec S u a z s b) {i : Expr Γ ℕ} {j : ℕ}
    (hi : Reads u a z s b i j) :
    Reads u a z s b (C.padded i) (if ∃ x, S.key x = j then 1 else 0) := by
  apply readIf h.size hi
  · intro past
    have miss : ¬ ∃ x, S.key x = j := by
      rintro ⟨x, rfl⟩
      exact (S.bounded x).not_ge past
    exact ⟨Nat.zero_le _, (ite_eq_right miss).symm⟩
  · exact fun lt ↦ h.active hi (lt_of_not_ge lt)

/-- A readable stride and an in-range address suffice to decode both coordinates. -/
private theorem coordinates {i stride : Expr Γ ℕ} {j : ℕ}
    (hi : Reads u a z s b i j) (hw : Reads u a z s b stride W)
    (jb : j ≤ b) (pos : 0 < W) (wb : W ≤ b) :
    Reads u a z s b (i.head stride) (j / W) ∧ Reads u a z s b (i.tail stride) (j % W) := by
  have p := pos.trans_eq hw.eval.symm
  have len := hi.eval.trans_le jb
  have bound := hw.eval.trans_le wb
  exact ⟨⟨Expr.head_ok hi.ok hw.ok len p bound,
    by rw [Expr.head, Expr.divN_eval, hi.eval, hw.eval]⟩,
    ⟨Expr.tail_ok hi.ok hw.ok len p bound,
      by rw [Expr.tail, Expr.modN_eval, hi.eval, hw.eval]⟩⟩

/-- A fiber specification is used only with the address of a genuine row.
The stride need not be positive when there is no physical address to test. -/
theorem sigma (h : C.Spec S u a z s b) {F : Expr Γ ℕ → SlotCode Γ} {stride : Expr Γ ℕ}
    (hW : ∀ x, (T x).size ≤ W) (hw : Reads u a z s b stride W) (wb : W ≤ b)
    (room : S.size * W ≤ b)
    (fiber : ∀ x i, Reads u a z s b i (S.key x) → (F i).Spec (T x) u a z s b) :
    (C.sigma F stride).Spec (S.sigma T W hW) u a z s b := by
  refine ⟨⟨⟨h.size.ok, hw.ok, h.size.eval.trans_le h.bound, hw.eval.trans_le wb⟩,
    congrArg₂ Nat.mul h.size.eval hw.eval⟩, room, ?_⟩
  intro i j hi hj
  change j < S.size * W at hj
  have pos : 0 < W := Nat.pos_of_ne_zero fun e ↦ by simp [e] at hj
  have row := (Nat.div_lt_iff_lt_mul pos).mpr hj
  obtain ⟨hh, ht⟩ := coordinates hi hw (hj.le.trans room) pos wb
  refine readBit (S.sigma_hit_iff T hW j).symm ?_
  apply readIf (h.active hh row) (show Reads u a z s b (lit 0) 0 from ⟨Nat.zero_le _, rfl⟩)
  · intro inactive
    have miss : ¬ ∃ x, S.key x = j / W ∧ ∃ y, (T x).key y = j % W := by
      rintro ⟨x, hx, _⟩
      rw [ite_eq_left (show ∃ x, S.key x = j / W from ⟨x, hx⟩)] at inactive
      exact Nat.not_succ_le_zero _ inactive
    exact ⟨Nat.zero_le _, (ite_eq_right miss).symm⟩
  · intro active
    have hit : ∃ x, S.key x = j / W := by
      by_contra miss
      rw [ite_eq_right miss] at active
      exact active le_rfl
    obtain ⟨x, hx⟩ := hit
    have spec := fiber x (i.head stride) ⟨hh.ok, hh.eval.trans hx.symm⟩
    refine readBit ?_ (spec.padded ht)
    constructor
    · exact fun hy ↦ ⟨x, hx, hy⟩
    · rintro ⟨x', hx', hy⟩
      obtain rfl := S.injective (hx'.trans hx.symm)
      exact hy

/-- Product tests inherit both kinds of holes from the component layouts. -/
theorem prod {R : Slots B} (h : C.Spec S u a z s b) (k : D.Spec R u a z s b)
    (room : S.size * R.size ≤ b) : (C.prod D).Spec (S.prod R) u a z s b := by
  have pair := h.sigma (P := fun _ ↦ B) (T := fun _ ↦ R) (F := fun _ ↦ D)
    (fun _ ↦ le_rfl) k.size k.bound room (fun _ _ _ ↦ k)
  refine pair.transport rfl ?_
  intro j
  constructor
  · rintro ⟨⟨x, y⟩, hj⟩
    exact ⟨(x, y), hj⟩
  · rintro ⟨⟨x, y⟩, hj⟩
    exact ⟨⟨x, y⟩, hj⟩

end Spec
end SlotCode
end OnlineMetricMatching.PathAllocation.LocalArrays
