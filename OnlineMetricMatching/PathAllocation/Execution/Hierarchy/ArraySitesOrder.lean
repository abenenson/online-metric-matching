module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find

/-!
# Sites in order of first appearance

`label` selects the first copy of each site. Its number belongs to `reps`.
Counting representatives strictly before this number gives the inverse of
`enum`, the canonical enumeration of sites. This works also for empty inputs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySites

open Finset

variable {S X : Type} [Fintype S] {v : S → X}
  (f : S ≃ Fin (Fintype.card S)) (hv : Function.Surjective v)

include hv in
theorem exists_label (x : X) :
    ∃ i : S, v i = x ∧ ∀ j, v j = x → (f i).val ≤ (f j).val := by
  classical
  have h : ∃ n : ℕ, ∃ i, v i = x ∧ (f i).val = n := by
    obtain ⟨i, hi⟩ := hv x
    exact ⟨_, i, hi, rfl⟩
  obtain ⟨i, hi, e⟩ := Nat.find_spec h
  exact ⟨i, hi, fun j hj ↦ e.trans_le (Nat.find_min' h ⟨j, hj, rfl⟩)⟩

/-- Copy of `x` with least input number. -/
def label (x : X) : S := (exists_label f hv x).choose

theorem label_spec (x : X) : v (label f hv x) = x :=
  (exists_label f hv x).choose_spec.1

/-- First position of the site in the input. -/
def first (x : X) : ℕ := (f (label f hv x)).val

theorem first_le (i : S) : first f hv (v i) ≤ (f i).val :=
  (exists_label f hv (v i)).choose_spec.2 i rfl

theorem first_lt (x : X) : first f hv x < Fintype.card S := (f _).isLt

theorem first_injective : Function.Injective (first f hv) := by
  intro x y h
  have e : label f hv x = label f hv y := f.injective (Fin.ext h)
  simpa only [label_spec f hv] using congrArg v e

variable [Fintype X]

/-- Copy numbers selected as site representatives. -/
def reps : Finset ℕ := univ.image (first f hv)

theorem first_mem (x : X) : first f hv x ∈ reps f hv :=
  mem_image_of_mem _ (mem_univ x)

theorem card_reps : (reps f hv).card = Fintype.card X := by
  rw [reps, card_image_of_injective _ (first_injective f hv), card_univ]

theorem mem_reps_iff (i : S) : (f i).val ∈ reps f hv ↔ first f hv (v i) = (f i).val := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := mem_image.mp h
    have e : label f hv x = i := f.injective (Fin.ext hx)
    rw [← e, label_spec f hv]
    rfl
  · intro h
    rw [← h]
    exact first_mem f hv _

/-- Number of distinct sites among the first `n` copies. -/
def before (n : ℕ) : ℕ := ((range n).filter (· ∈ reps f hv)).card

theorem before_all : before f hv (Fintype.card S) = Fintype.card X := by
  have h : (range (Fintype.card S)).filter (· ∈ reps f hv) = reps f hv := by
    ext i
    rw [mem_filter]
    refine ⟨And.right, fun hi ↦ ⟨?_, hi⟩⟩
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (first_lt f hv x)
  rw [before, h, card_reps]

theorem before_lt {i j : ℕ} (hi : i ∈ reps f hv) (h : i < j) :
    before f hv i < before f hv j := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono h.le), fun sub ↦ ?_⟩
  exact (lt_irrefl i) (mem_range.mp (mem_filter.mp
    (sub (mem_filter.mpr ⟨mem_range.mpr h, hi⟩))).1)

/-- Zero-based site number. -/
def rank (x : X) : Fin (Fintype.card X) :=
  ⟨before f hv (first f hv x), (before_lt f hv (first_mem f hv x)
    (first_lt f hv x)).trans_eq (before_all f hv)⟩

theorem rank_lt_iff (x y : X) : rank f hv x < rank f hv y ↔ first f hv x < first f hv y := by
  refine ⟨fun h ↦ ?_, before_lt f hv (first_mem f hv x)⟩
  rcases lt_trichotomy (first f hv x) (first f hv y) with lt | eq | gt
  · exact lt
  · exact False.elim ((ne_of_lt h) (congrArg _ (first_injective f hv eq)))
  · exact False.elim ((not_lt_of_ge h.le) (before_lt f hv (first_mem f hv y) gt))

theorem rank_bijective : Function.Bijective (rank f hv) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro x y e
  apply first_injective f hv
  exact le_antisymm (le_of_not_gt fun h ↦ e.symm.not_lt ((rank_lt_iff f hv y x).mpr h))
    (le_of_not_gt fun h ↦ e.not_lt ((rank_lt_iff f hv x y).mpr h))

/-- Enumeration by increasing least copy index. -/
def enum : Fin (Fintype.card X) ≃ X := (Equiv.ofBijective _ (rank_bijective f hv)).symm

@[simp] theorem rank_enum (j : Fin (Fintype.card X)) : rank f hv (enum f hv j) = j :=
  (enum f hv).symm_apply_apply j

theorem enum_strictMono : StrictMono (fun j ↦ first f hv (enum f hv j)) := by
  intro i j h
  exact (rank_lt_iff f hv _ _).mp (by simpa only [rank_enum] using h :
    rank f hv (enum f hv i) < rank f hv (enum f hv j))

/-- Site index of an arbitrary copy. -/
def site (i : S) : Fin (Fintype.card X) := rank f hv (v i)

@[simp] theorem enum_site (i : S) : enum f hv (site f hv i) = v i :=
  (enum f hv).apply_symm_apply _

@[simp] theorem site_label (j : Fin (Fintype.card X)) :
    site f hv (label f hv (enum f hv j)) = j := by
  rw [site, label_spec f hv, rank_enum]

theorem site_eq_iff (i j : S) : site f hv i = site f hv j ↔ v i = v j :=
  (rank_bijective f hv).injective.eq_iff

theorem rank_le_first (x : X) : (rank f hv x).val ≤ first f hv x :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem site_le (i : S) : (site f hv i).val ≤ (f i).val :=
  (rank_le_first f hv (v i)).trans (first_le f hv i)

theorem label_site (i : S) :
    label f hv (enum f hv (site f hv i)) = i ↔ (f i).val ∈ reps f hv := by
  rw [enum_site, mem_reps_iff, first, ← Fin.ext_iff, f.injective.eq_iff]

end OnlineMetricMatching.PathAllocation.ArraySites
