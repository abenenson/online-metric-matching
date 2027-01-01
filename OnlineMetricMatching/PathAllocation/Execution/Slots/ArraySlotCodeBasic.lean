module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayScanSums
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites

/-!
# Testing membership in a padded array

`SlotCode.Spec` connects expressions for the size and occupancy of an array
to a mathematical layout. Only addresses below the size are tested. Dense
arrays, optional values and disjoint sums can all be tested without a decoder.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open ArraySites (Reads)
open Expr (lit ifLE)
open scoped Classical

/-- Expressions for a physical length and a test at a supplied address. -/
structure SlotCode (Γ : Scope) where
  size : Expr Γ ℕ
  active : Expr Γ ℕ → Expr Γ ℕ

namespace SlotCode
variable {Γ : Scope} {A B : Type}

/-- The test returns a bit. No expression needs to choose an inverse of the key. -/
structure Spec (C : SlotCode Γ) (S : Slots A) (u : Input) (a : Mem) (z : Γ.Val)
    (s b : ℕ) : Prop where
  size : Reads u a z s b C.size S.size
  bound : S.size ≤ b
  active : ∀ {i : Expr Γ ℕ} {j : ℕ}, Reads u a z s b i j → j < S.size →
    Reads u a z s b (C.active i) (if ∃ x, S.key x = j then 1 else 0)

/-- Every in-range address is occupied. -/
def dense (count : Expr Γ ℕ) : SlotCode Γ := ⟨count, fun _ ↦ lit 1⟩

/-- Address zero denotes none. Decrement before testing a present value. -/
def option (C : SlotCode Γ) : SlotCode Γ where
  size := C.size.succ
  active i := ifLE i (lit 0) (lit 1) (C.active i.pred)

/-- Subtract the offset only for an address in the right summand. -/
def sum (C D : SlotCode Γ) : SlotCode Γ where
  size := C.size.add D.size
  active i := ifLE C.size i (D.active (i.sub C.size)) (C.active i)

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {C D : SlotCode Γ} {S : Slots A} {T : Slots B} {i : Expr Γ ℕ} {j : ℕ}

/-- Prove a conditional read by checking each branch only under its own guard. -/
theorem readIf {x y yes no : Expr Γ ℕ} {m n v : ℕ}
    (hx : Reads u a z s b x m) (hy : Reads u a z s b y n)
    (pos : m ≤ n → Reads u a z s b yes v) (neg : ¬ m ≤ n → Reads u a z s b no v) :
    Reads u a z s b (ifLE x y yes no) v := by
  constructor
  · refine ⟨hx.ok, hy.ok, fun h ↦ (pos ?_).ok, fun h ↦ (neg ?_).ok⟩ <;>
      rwa [hx.eval, hy.eval] at h
  · change (if x.eval u a z ≤ y.eval u a z then yes.eval u a z else no.eval u a z) = v
    rw [hx.eval, hy.eval]
    split
    · exact (pos ‹_›).eval
    · exact (neg ‹_›).eval

/-- Change the description of the occupied addresses without changing the test. -/
theorem readBit {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q)
    (h : Reads u a z s b i (if p then 1 else 0)) :
    Reads u a z s b i (if q then 1 else 0) :=
  ⟨h.ok, h.eval.trans (by simp only [e])⟩

namespace Spec

/-- Positivity is the form of the test used by guarded sums. -/
theorem active_iff (h : C.Spec S u a z s b) (hi : Reads u a z s b i j) (hj : j < S.size) :
    0 < (C.active i).eval u a z ↔ ∃ x, S.key x = j := by
  rw [(h.active hi hj).eval]
  split <;> simp_all

/-- A reindexing can change the domain type while preserving physical addresses. -/
theorem transport (h : C.Spec S u a z s b) (size : S.size = T.size)
    (keys : ∀ j, (∃ x, S.key x = j) ↔ ∃ y, T.key y = j) :
    C.Spec T u a z s b where
  size := ⟨h.size.ok, h.size.eval.trans size⟩
  bound := size.symm.trans_le h.bound
  active hi hj := readBit (keys _) (h.active hi (hj.trans_eq size.symm))

/-- A dense layout needs only its length and a proof that it has no holes. -/
theorem dense (count : Reads u a z s b i S.size) (bound : S.size ≤ b) (one : 1 ≤ b)
    (full : ∀ j < S.size, ∃ x, S.key x = j) : (SlotCode.dense i).Spec S u a z s b where
  size := count
  bound := bound
  active _ hj := ⟨one, (ite_eq_left (full _ hj)).symm⟩

/-- Finite intervals are dense, including the empty interval. -/
theorem fin {n : ℕ} (count : Reads u a z s b i n) (bound : n ≤ b) (one : 1 ≤ b) :
    (SlotCode.dense i).Spec (Slots.fin n) u a z s b :=
  dense count bound one fun j hj ↦ ⟨⟨j, hj⟩, rfl⟩

/-- A site numbering by an equivalence is dense. -/
theorem sites {n : ℕ} (e : A ≃ Fin n) (count : Reads u a z s b i n)
    (bound : n ≤ b) (one : 1 ≤ b) :
    (SlotCode.dense i).Spec (Slots.sites e) u a z s b :=
  dense count bound one fun j hj ↦ ⟨e.symm ⟨j, hj⟩, by simp⟩

/-- The extra address is always active, even if the original layout is empty. -/
theorem option (h : C.Spec S u a z s b) (room : S.size + 1 ≤ b) :
    C.option.Spec S.option u a z s b := by
  refine ⟨⟨⟨h.size.ok, trivial⟩, congrArg Nat.succ h.size.eval⟩, room, ?_⟩
  intro i j hi hj
  change j < S.size + 1 at hj
  apply readIf hi (show Reads u a z s b (lit 0) 0 from ⟨Nat.zero_le _, rfl⟩)
  · intro hz
    have hit : ∃ x, S.option.key x = j := ⟨none, (Nat.eq_zero_of_le_zero hz).symm⟩
    exact ⟨(Nat.le_add_left 1 S.size).trans room, (ite_eq_left hit).symm⟩
  · intro hz
    have hp : Reads u a z s b i.pred (j - 1) :=
      ⟨⟨hi.ok, trivial⟩, congrArg (· - 1) hi.eval⟩
    refine readBit ?_ (h.active hp (by omega))
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨some x, by rw [Slots.option_key_some, hx]; omega⟩
    · rintro ⟨_ | x, hx⟩
      · rw [Slots.option_key_none] at hx
        omega
      · rw [Slots.option_key_some] at hx
        exact ⟨x, by omega⟩

/-- Only the selected half of a disjoint sum needs an in-range test. -/
theorem sum (h : C.Spec S u a z s b) (k : D.Spec T u a z s b)
    (room : S.size + T.size ≤ b) : (C.sum D).Spec (S.sum T) u a z s b := by
  refine ⟨⟨⟨h.size.ok, k.size.ok, k.size.eval.trans_le k.bound⟩,
    congrArg₂ Nat.add h.size.eval k.size.eval⟩, room, ?_⟩
  intro i j hi hj
  change j < S.size + T.size at hj
  apply readIf h.size hi
  · intro right
    have hd : Reads u a z s b (i.sub C.size) (j - S.size) :=
      ⟨⟨hi.ok, h.size.ok, h.size.eval.trans_le h.bound⟩, congrArg₂ Nat.sub hi.eval h.size.eval⟩
    refine readBit ?_ (k.active hd (by omega))
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨.inr y, by rw [Slots.sum_key_inr, hy]; omega⟩
    · rintro ⟨x | y, he⟩
      · rw [Slots.sum_key_inl] at he
        exact False.elim ((S.bounded x).not_ge (he.symm ▸ right))
      · rw [Slots.sum_key_inr] at he
        exact ⟨y, by omega⟩
  · intro left
    refine readBit ?_ (h.active hi (lt_of_not_ge left))
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨.inl x, hx⟩
    · rintro ⟨x | y, he⟩
      · exact ⟨x, he⟩
      · rw [Slots.sum_key_inr] at he
        omega

end Spec
end SlotCode
end OnlineMetricMatching.PathAllocation.LocalArrays
