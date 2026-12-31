module

public import OnlineMetricMatching.RunningTime.AugmentingPaths

/-!
# Real and index work of fixed order scans

The cost semantics uses real reads, writes, arithmetic and comparisons,
and index reads, writes, tests, increments and branches. Arrays have
direct indexed access. A conditional reserves slots for the more
expensive branch. Every sweep charges every entry, including bounds
tests. These counts describe array operations before machine lowering.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

namespace Work

structure Run (α : Type) where
  value : α
  real : ℕ
  index : ℕ

variable {α β : Type} {m : ℕ}

def Run.steps (p : Run α) := p.real + p.index

def pureCost (r i : ℕ) (x : α) : Run α := ⟨x,r,i⟩

def thenDo (p : Run α) (f : α → Run β) : Run β :=
  let q := f p.value
  ⟨q.value,p.real + q.real,p.index + q.index⟩

def sweep (f : Fin m → Run α) : Run (Vector α m) :=
  ⟨Vector.ofFn (fun i ↦ (f i).value),∑ i, (f i).real,
    2 + ∑ i, ((f i).index + 4)⟩

lemma then_steps (p : Run α) (f : α → Run β) :
    (thenDo p f).steps = p.steps + (f p.value).steps := by
  simp only [thenDo,Run.steps]
  omega

lemma sweep_steps (f : Fin m → Run α) {b : ℕ} (h : ∀ i, (f i).steps ≤ b) :
    (sweep f).steps ≤ 2 + m * (b + 4) := by
  have ht : ∑ i, ((f i).real + ((f i).index + 4)) ≤ ∑ _ : Fin m, (b + 4) := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [← add_assoc]
    exact Nat.add_le_add_right (h i) 4
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  simp only [sweep,Run.steps,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  linarith

/-- Compare two optional labels, copying an index payload of width w.
Three real cell accesses and one comparison suffice. -/
def compare (w : ℕ) (a b : Option (Entry α)) : Run (Option (Entry α)) :=
  pureCost 4 (10 + 6*w) (prefer a b)

/-- Scan in increasing priority. The recursive form processes the tail
before comparing with the head, so the head wins ties. -/
def minimum (w : ℕ) : {m : ℕ} → (Fin m → Run (Option (Entry α))) → Run (Option (Entry α))
  | 0, _ => pureCost 0 2 none
  | _+1, f => thenDo (minimum w (Fin.tail f)) fun b ↦
      thenDo (f 0) fun a ↦ thenDo (pureCost 0 4 ()) fun _ ↦ compare w a b

lemma minimum_value (w : ℕ) (f : Fin m → Run (Option (Entry α))) :
    (minimum w f).value = scan (fun i ↦ (f i).value) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [minimum,thenDo,compare,pureCost,scan,ih]
    rfl

lemma minimum_steps (w : ℕ) (f : Fin m → Run (Option (Entry α))) {b : ℕ}
    (h : ∀ i, (f i).steps ≤ b) :
    (minimum w f).steps ≤ 2 + m * (b + 18 + 6*w) := by
  induction m with
  | zero => simp [minimum,pureCost,Run.steps]
  | succ m ih =>
    simp only [minimum,then_steps]
    have ht := ih (Fin.tail f) (fun i ↦ h i.succ)
    have he := h 0
    simp only [compare,pureCost,Run.steps] at *
    linarith

variable {n k : ℕ}

/-- Each iteration reads one label and tests it against the sought copy. -/
def findOwner (a : Fin n → Fin k) (s : Fin k) :=
  minimum 1 fun i ↦ pureCost 1 6 (if a i = s then some (⟨0,i⟩ : Entry (Fin n)) else none)

lemma owner_value (a : Fin n → Fin k) (s : Fin k) :
    (findOwner a s).value = owner a s := by
  rw [findOwner,minimum_value]
  rfl

lemma owner_steps (a : Fin n → Fin k) (s : Fin k) :
    (findOwner a s).steps ≤ 2 + n * 31 := by
  exact minimum_steps (b := 7) _ _ (fun _ ↦ le_rfl)

end Work

end OnlineMetricMatching.RunningTime.Paths
