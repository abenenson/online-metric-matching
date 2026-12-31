module

public import OnlineMetricMatching.RunningTime.Paths.OrderedScan

/-!
# Simple residual paths ending at a free copy

An occupied copy has a unique reverse edge to its owner. Contracting it
with the following forward edge gives one reassignment. The inductive
path records only moves of rows still on their original edges, so a path
from a copy leaves that copy free and fills the terminal free label.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

def score (C : Fin n → Fin k → ℝ) (b : Fin n → Fin k) := ∑ i, C i (b i)

def Optimal (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) :=
  Injective a ∧ ∀ b, Injective b → score C a ≤ score C b

def changed (a b : Fin n → Fin k) := univ.filter (fun i ↦ b i ≠ a i)

lemma score_update (C : Fin n → Fin k → ℝ) (b : Fin n → Fin k) (i : Fin n) (s : Fin k) :
    score C (update b i s) = score C b + (C i s - C i (b i)) := by
  unfold score
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j ↦ C j (b j)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, C j (update b i s j) =
      ∑ j ∈ univ.erase i, C j (b j) :=
    sum_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
  rw [he,update_self]
  ring

lemma replace_inj (hb : Injective b) (hs : s ∉ used b) (i : Fin n) :
    Injective (update b i s) := by
  intro x y h
  by_cases hx : x = i
  · subst x
    by_contra hy
    rw [update_self,update_of_ne (Ne.symm hy)] at h
    exact hs (mem_used.mpr ⟨y,h.symm⟩)
  by_cases hy : y = i
  · subst y
    rw [update_self,update_of_ne hx] at h
    exact (hs (mem_used.mpr ⟨x,h⟩)).elim
  rw [update_of_ne hx,update_of_ne hy] at h
  exact hb h

lemma replace_avoids (hb : Injective b) (hs : s ∉ used b) (i : Fin n) :
    b i ∉ used (update b i s) := by
  intro hh
  obtain ⟨j,hj⟩ := mem_used.mp hh
  by_cases h : j = i
  · subst j
    rw [update_self] at hj
    exact hs (mem_used.mpr ⟨i,hj.symm⟩)
  rw [update_of_ne h] at hj
  exact h (hb hj)

lemma changed_restore (h : b i ≠ a i) :
    (changed a (update b i (a i))).card < (changed a b).card := by
  apply card_lt_card
  refine ⟨?_,fun hs ↦ ?_⟩
  · intro j hj
    by_cases he : j = i
    · simp [changed,he] at hj
    simpa [changed,he] using hj
  have ht := hs (show i ∈ changed a b by simp [changed,h])
  simp [changed] at ht

inductive Path (a : Fin n → Fin k) (f : Fin k) :
    Fin k → (Fin n → Fin k) → Prop
  | stop (hf : f ∉ used a) : Path a f f a
  | step {s : Fin k} {b : Fin n → Fin k} (tail : Path a f s b) (i : Fin n) (hi : b i = a i) :
      Path a f (a i) (update b i s)

lemma Path.legal (h : Path a f s b) (ha : Injective a) :
    Injective b ∧ s ∉ used b ∧ f ∉ used a ∧ insert s (used b) = insert f (used a) := by
  induction h with
  | stop hf => exact ⟨ha,hf,hf,rfl⟩
  | @step t d _ i hi ih =>
    obtain ⟨hd,ht,hf,he⟩ := ih
    refine ⟨replace_inj hd ht i,hi ▸ replace_avoids hd ht i,hf,?_⟩
    rw [← he,← hi]
    ext x
    simp only [mem_insert,mem_used,Set.mem_range]
    constructor
    · rintro (rfl|⟨j,rfl⟩)
      · exact Or.inr ⟨_,rfl⟩
      by_cases hj : j = i
      · simp [hj]
      exact Or.inr ⟨j,(update_of_ne hj _ _).symm⟩
    rintro (rfl|⟨j,rfl⟩)
    · exact Or.inr ⟨i,update_self ..⟩
    by_cases hj : j = i
    · simp [hj]
    exact Or.inr ⟨j,update_of_ne hj _ _⟩

lemma changed_step (a b : Fin n → Fin k) (i : Fin n) (s : Fin k) :
    (changed a (update b i s)).card ≤ (changed a b).card + 1 := by
  apply le_trans _ (card_insert_le i (changed a b))
  apply card_le_card
  intro j hj
  by_cases he : j = i
  · simp [he]
  exact mem_insert_of_mem (by simpa [changed,he] using hj : j ∈ changed a b)

end OnlineMetricMatching.RunningTime.Paths
