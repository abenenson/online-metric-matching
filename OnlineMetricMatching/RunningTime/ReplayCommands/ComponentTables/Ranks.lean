module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Propagation
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Increasing enumerations of copies and histories

Compacting an increasing subsequence places its ith surviving entry
at offset i. This applies to global copy labels and to the chronological
order obtained by reversing both indices of a newest-first slice.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Local
open scoped Classical
variable {X : Type} [MetricSpace X] {v : Fin k → X} {H : ℝ}

variable {m : ℕ} {c : Local.Part X H}

def before (f : Fin m → Fin n) (j : ℕ) :=
  (univ.filter fun i ↦ (f i).val < j).card

lemma before_zero (f : Fin m → Fin n) : before f 0 = 0 := by simp [before]

lemma before_end (f : Fin m → Fin n) : before f n = m := by simp [before]

lemma before_at {f : Fin m → Fin n} (hf : StrictMono f) (i : Fin m) :
    before f (f i).val = i.val := by
  have e : (univ.filter fun u ↦ (f u).val < (f i).val) = Iio i := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    exact hf.lt_iff_lt
  rw [before,e,Fin.card_Iio]

lemma before_add {f : Fin m → Fin n} (hf : StrictMono f) (i : Fin m) :
    before f ((f i).val+1) = i.val+1 := by
  have e : (univ.filter fun u ↦ (f u).val < (f i).val+1) = Iic i := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_Iic,Nat.lt_succ_iff]
    exact hf.le_iff_le
  rw [before,e,Fin.card_Iic]

lemma before_skip {f : Fin m → Fin n} (j : Fin n) (hj : j ∉ Set.range f) :
    before f (j.val+1) = before f j.val := by
  unfold before
  congr 1
  ext i
  have hn : (f i).val ≠ j.val := fun e ↦ hj ⟨i,Fin.ext e⟩
  simp only [mem_filter,mem_univ,true_and]
  omega

def globalNum (e : Numbering v c) (i : Fin (Fintype.card (Index v c))) := (e.symm i).val

lemma global_strict (e : Numbering v c) : StrictMono (globalNum e) :=
  fun _ _ h ↦ e.symm.strictMono h

lemma global_range (e : Numbering v c) (j : Fin k) :
    j ∈ Set.range (globalNum e) ↔ label H (v j) = c := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property
  intro hj
  exact ⟨e ⟨j,hj⟩,by simp [globalNum]⟩

lemma select_strict {ι : Type} [DecidableEq ι] (c : ι) (q : Fin n → ι) :
    StrictMono (Slice.select c q).atPos := by
  induction q using Fin.consInduction with
  | elim0 => exact fun i ↦ Fin.elim0 i
  | cons x q ih =>
    rw [Slice.select_push]
    by_cases he : x = c
    · rw [ite_eq_left he]
      change StrictMono (Fin.cons (0 : Fin (_+1)) (Fin.succ ∘ (Slice.select c q).atPos))
      exact Fin.strictMono_cons.mpr ⟨fun _ ↦ Fin.succ_pos _,fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (ih h)⟩
    rw [ite_eq_right he]
    exact fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (ih h)

def position (x : Fin n → X) (c : Local.Part X H) (i : Fin (rows x c).len) :=
  ((rows x c).atPos i.rev).rev

lemma position_strict (x : Fin n → X) (c : Local.Part X H) : StrictMono (position x c) := by
  intro i j h
  exact Fin.rev_lt_rev.mpr (select_strict c _ (Fin.rev_lt_rev.mpr h))

lemma position_range (x : Fin n → X) (c : Local.Part X H) (j : Fin n) :
    j ∈ Set.range (position x c) ↔ label H (x j.rev) = c := by
  rw [← show (∃ i, (rows x c).atPos i = j.rev) ↔ label H (x j.rev) = c from
    Slice.occurs c (label H ∘ x) _]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,by simp [position]⟩
  rintro ⟨i,he⟩
  exact ⟨i.rev,by simp [position,he]⟩

lemma size_le (v : Fin k → X) (c : Local.Part X H) :
    Fintype.card (Index v c) ≤ k := by
  simpa using Fintype.card_le_of_injective (fun i : Index v c ↦ i.val) Subtype.val_injective

end OnlineMetricMatching.RunningTime.Doubling
