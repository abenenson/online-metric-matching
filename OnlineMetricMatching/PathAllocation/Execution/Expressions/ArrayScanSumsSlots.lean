module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Padded array layouts

A `Slots` layout embeds the logical indices in a range of physical addresses.
Restrictions keep the old addresses. Dependent pairs reserve a whole row even
for a short or empty fiber. `Slots.sum_range` removes holes from a sum.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- Physical addresses need not fill the allocated range. -/
structure Slots (A : Type) where
  size : ℕ
  key : A → ℕ
  bounded : ∀ i, key i < size
  injective : Function.Injective key

namespace Slots
variable {A B : Type} {n : ℕ}

/-- The index is its own address. -/
def fin (n : ℕ) : Slots (Fin n) :=
  ⟨n, Fin.val, Fin.isLt, Fin.val_injective⟩

/-- Site numbers are supplied by the caller. -/
def sites (e : A ≃ Fin n) : Slots A :=
  ⟨n, fun i ↦ e i, fun i ↦ (e i).isLt, Fin.val_injective.comp e.injective⟩

/-- Remove indices without renumbering the survivors. -/
def restrict (S : Slots A) (p : A → Prop) : Slots {i // p i} :=
  ⟨S.size, fun i ↦ S.key i.val, fun i ↦ S.bounded i.val,
    S.injective.comp Subtype.val_injective⟩

/-- Place the second layout immediately after the first, including its holes. -/
def sum (S : Slots A) (T : Slots B) : Slots (A ⊕ B) where
  size := S.size + T.size
  key := Sum.elim S.key fun j ↦ S.size + T.key j
  bounded := by
    rintro (i | j)
    · exact (S.bounded i).trans_le (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (T.bounded j) _
  injective := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (S.injective h)
    · exact False.elim (((S.bounded i).trans_le (Nat.le_add_right _ (T.key j'))).ne h)
    · exact False.elim (((S.bounded i').trans_le (Nat.le_add_right _ (T.key j))).ne h.symm)
    · exact congrArg Sum.inr (T.injective (Nat.add_left_cancel h))

/-- Reserve zero for the missing value. -/
def option (S : Slots A) : Slots (Option A) where
  size := S.size + 1
  key x := x.elim 0 (fun i ↦ S.key i + 1)
  bounded := by
    rintro (_ | i)
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (S.bounded i)
  injective := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim (Nat.succ_ne_zero _ h.symm)
    · exact False.elim (Nat.succ_ne_zero _ h)
    · exact congrArg some (S.injective (Nat.succ.inj h))

/-- The row of a valid address. A valid column already implies positive width. -/
theorem row_div (i : ℕ) {j W : ℕ} (hj : j < W) : (i * W + j) / W = i := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),
    Nat.div_eq_of_lt hj, Nat.zero_add]

/-- The column of a valid address. -/
theorem row_mod (i : ℕ) {j W : ℕ} (hj : j < W) : (i * W + j) % W = j := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Any valid row and column fit in the rectangular allocation. -/
theorem row_lt {i m j W : ℕ} (hi : i < m) (hj : j < W) :
    i * W + j < m * W := by
  apply (Nat.add_lt_add_left hj (i * W)).trans_le
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

/-- Row-major storage with the second layout as the row. -/
def prod (S : Slots A) (T : Slots B) : Slots (A × B) where
  size := S.size * T.size
  key x := S.key x.1 * T.size + T.key x.2
  bounded x := row_lt (S.bounded x.1) (T.bounded x.2)
  injective := by
    intro x y h
    apply Prod.ext
    · apply S.injective
      simpa only [row_div _ (T.bounded _)] using congrArg (· / T.size) h
    · apply T.injective
      simpa only [row_mod _ (T.bounded _)] using congrArg (· % T.size) h

/-- Pad every fiber to width `W`. The bound can be loose and may be zero. -/
def sigma {F : A → Type} (S : Slots A) (T : ∀ i, Slots (F i)) (W : ℕ)
    (hW : ∀ i, (T i).size ≤ W) : Slots (Sigma F) where
  size := S.size * W
  key x := S.key x.1 * W + (T x.1).key x.2
  bounded x := row_lt (S.bounded x.1) (((T x.1).bounded x.2).trans_le (hW x.1))
  injective := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have col : ∀ i j, (T i).key j < W := fun i j ↦ ((T i).bounded j).trans_le (hW i)
    change S.key i * W + (T i).key j = S.key i' * W + (T i').key j' at h
    have he : i = i' := by
      apply S.injective
      simpa only [row_div _ (col i j), row_div _ (col i' j')] using congrArg (· / W) h
    subst i'
    exact congrArg (Sigma.mk i) ((T i).injective (Nat.add_left_cancel h))

@[simp] theorem fin_key (i : Fin n) : (fin n).key i = i.val := rfl

@[simp] theorem sites_key (e : A ≃ Fin n) (i : A) : (sites e).key i = (e i).val := rfl

@[simp] theorem restrict_key (S : Slots A) (p : A → Prop) (i : {i // p i}) :
    (S.restrict p).key i = S.key i.val := rfl

@[simp] theorem sum_key_inl (S : Slots A) (T : Slots B) (i : A) :
    (S.sum T).key (.inl i) = S.key i := rfl

@[simp] theorem sum_key_inr (S : Slots A) (T : Slots B) (j : B) :
    (S.sum T).key (.inr j) = S.size + T.key j := rfl

@[simp] theorem option_key_none (S : Slots A) : S.option.key none = 0 := rfl

@[simp] theorem option_key_some (S : Slots A) (i : A) :
    S.option.key (some i) = S.key i + 1 := rfl

@[simp] theorem prod_key (S : Slots A) (T : Slots B) (x : A × B) :
    (S.prod T).key x = S.key x.1 * T.size + T.key x.2 := rfl

@[simp] theorem sigma_key {F : A → Type} (S : Slots A) (T : ∀ i, Slots (F i)) (W : ℕ)
    (hW : ∀ i, (T i).size ≤ W) (x : Sigma F) :
    (S.sigma T W hW).key x = S.key x.1 * W + (T x.1).key x.2 := rfl

/-- Sum over the image of the keys, dropping the zero terms at unused addresses. -/
theorem sum_range [Fintype A] {M : Type} [AddCommMonoid M] (S : Slots A)
    (body : ℕ → M) (f : A → M) (hit : ∀ i, body (S.key i) = f i)
    (miss : ∀ j < S.size, (¬ ∃ i, S.key i = j) → body j = 0) :
    ∑ j ∈ Finset.range S.size, body j = ∑ i, f i := by
  have sub : Finset.univ.image S.key ⊆ Finset.range S.size := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (S.bounded i)
  rw [← Finset.sum_subset sub (fun j hj h ↦ miss j (Finset.mem_range.mp hj)
    (by simpa using h)), Finset.sum_image S.injective.injOn]
  exact Finset.sum_congr rfl fun i _ ↦ hit i

end Slots
end OnlineMetricMatching.PathAllocation.LocalArrays
