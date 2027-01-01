module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn

/-!
# First successful test in a supplied numbering

A component supplies a numbering for its sites and its incoming copy labels.
Row and token indices already have their usual order. No numbering of an
arbitrary finite type is inferred from finiteness alone.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

/-- Slots are numbered from zero. A search visits the inverse images in order. -/
class ScanOrder (α : Type) where
  size : ℕ
  index : α ≃ Fin size

instance (n : ℕ) : ScanOrder (Fin n) := ⟨n, Equiv.refl _⟩

namespace ScanOrder

variable {α : Type} [ScanOrder α]

@[simp] theorem index_fin {n : ℕ} (i : Fin n) : index i = i := rfl

theorem size_eq_card (α : Type) [Fintype α] [ScanOrder α] :
    size (α := α) = Fintype.card α := by
  simpa using (Fintype.card_congr (index (α := α))).symm

/-- The input of a bounded left-to-right scan. -/
def slots (α : Type) [ScanOrder α] : List α := List.ofFn index.symm

@[simp] theorem length_slots (α : Type) [ScanOrder α] :
    (slots α).length = size (α := α) := by simp [slots]

end ScanOrder

open ScanOrder

variable {α : Type} [ScanOrder α] {p : α → Prop}

/-- Select the first successful site, label, row or token. -/
def pick (h : ∃ x, p x) : {x // p x} := by
  let s := univ.filter (fun i ↦ p (index.symm i))
  have ne : s.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨index x, by simp [s, hx]⟩
  exact ⟨index.symm (s.min' ne), (mem_filter.mp (min'_mem s ne)).2⟩

theorem pick_min (h : ∃ x, p x) {x : α} (hx : p x) : index (pick h).val ≤ index x := by
  simp only [pick, Equiv.apply_symm_apply]
  exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩)

theorem pick_eq_iff (h : ∃ x, p x) (x : α) :
    (pick h).val = x ↔ p x ∧ ∀ y, index y < index x → ¬ p y := by
  constructor
  · rintro rfl
    exact ⟨(pick h).property, fun _ lt hy ↦ lt.not_ge (pick_min h hy)⟩
  · rintro ⟨hx, before⟩
    exact index.injective (le_antisymm (pick_min h hx)
      (le_of_not_gt fun lt ↦ before _ lt (pick h).property))

/-- A Boolean implementation only has to agree on the individual tests. -/
theorem pick_scan (h : ∃ x, p x) (test : α → Bool) (ok : ∀ x, test x = true ↔ p x) :
    (slots α).find? test = some (pick h).val := by
  apply List.find?_ofFn_eq_some.mpr
  refine ⟨(ok _).mpr (pick h).property, index (pick h).val, index.symm_apply_apply _, ?_⟩
  intro j lt yes
  have m := pick_min h ((ok _).mp yes)
  rw [Equiv.apply_symm_apply] at m
  exact lt.not_ge m

end OnlineMetricMatching.PathAllocation
