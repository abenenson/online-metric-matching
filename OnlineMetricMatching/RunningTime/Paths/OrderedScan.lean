module

public import OnlineMetricMatching.Model

/-!
# Minimum in fixed label order

A missing candidate represents an unreachable vertex. A scan keeps the
earlier candidate on a tie. The same scan finds owners, relaxes residual
edges and chooses the first copy of an augmenting path.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

structure Entry (α : Type) where
  key : ℝ
  data : α

variable {α : Type} {m : ℕ}

def prefer : Option (Entry α) → Option (Entry α) → Option (Entry α)
  | none, b => b
  | a, none => a
  | some a, some b => if b.key < a.key then some b else some a

def scan : {m : ℕ} → (Fin m → Option (Entry α)) → Option (Entry α)
  | 0, _ => none
  | _ + 1, f => prefer (f 0) (scan (Fin.tail f))

def Beats (p : Option (Entry α)) (d : ℝ) := ∃ e, p = some e ∧ e.key ≤ d

variable {a b : Option (Entry α)} {d : ℝ} {e : Entry α}

lemma Beats.trans (h : Beats a d) {c : ℝ} (hc : d ≤ c) : Beats a c := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨_,rfl,hx.trans hc⟩

lemma prefer_left (h : Beats a d) : Beats (prefer a b) d := by
  obtain ⟨x,rfl,hx⟩ := h
  cases b with
  | none => exact ⟨_,rfl,hx⟩
  | some y =>
    simp only [prefer]
    split
    · next hy => exact ⟨_,rfl,hy.le.trans hx⟩
    exact ⟨_,rfl,hx⟩

lemma prefer_right (h : Beats b d) : Beats (prefer a b) d := by
  obtain ⟨x,rfl,hx⟩ := h
  cases a with
  | none => exact ⟨_,rfl,hx⟩
  | some y =>
    simp only [prefer]
    split
    · exact ⟨_,rfl,hx⟩
    next hy => exact ⟨_,rfl,(le_of_not_gt hy).trans hx⟩

lemma prefer_cases (h : prefer a b = some e) :
    a = some e ∨ b = some e ∧ ¬ Beats a e.key := by
  cases a with
  | none => exact Or.inr ⟨h,by simp [Beats]⟩
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      simp only [prefer] at h
      split at h
      · next ht =>
        cases h
        exact Or.inr ⟨rfl,by simp [Beats,ht.not_ge]⟩
      exact Or.inl h

lemma scan_source {f : Fin m → Option (Entry α)} (h : scan f = some e) :
    ∃ i, f i = some e := by
  induction m with
  | zero => simp [scan] at h
  | succ m ih =>
    rw [scan] at h
    rcases prefer_cases h with h|⟨h,_⟩
    · exact ⟨0,h⟩
    obtain ⟨i,hi⟩ := ih h
    exact ⟨i.succ,hi⟩

lemma scan_le (f : Fin m → Option (Entry α)) (i : Fin m) (h : Beats (f i) d) :
    Beats (scan f) d := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [scan]
    cases i using Fin.cases with
    | zero => exact prefer_left h
    | succ j => exact prefer_right (ih (Fin.tail f) j h)

variable {k n : ℕ}
def owner (a : Fin n → Fin k) (s : Fin k) :=
  scan fun i ↦ if a i = s then some (⟨0,i⟩ : Entry (Fin n)) else none

lemma owner_some {a : Fin n → Fin k} {s : Fin k} {e : Entry (Fin n)}
    (h : owner a s = some e) : a e.data = s := by
  obtain ⟨i,hi⟩ := scan_source h
  split at hi
  · cases hi
    assumption
  contradiction

lemma owner_none {a : Fin n → Fin k} {s : Fin k} (h : owner a s = none) :
    s ∉ used a := by
  rintro hs
  obtain ⟨i,rfl⟩ := mem_used.mp hs
  have he : Beats (owner a (a i)) 0 := by
    unfold owner
    apply scan_le _ i
    simp [Beats]
  rw [h] at he
  simp [Beats] at he

lemma owner_at {a : Fin n → Fin k} (ha : Injective a) (i : Fin n) :
    ∃ e, owner a (a i) = some e ∧ e.data = i := by
  cases h : owner a (a i) with
  | none => exact (owner_none h (mem_used.mpr ⟨_,rfl⟩)).elim
  | some e => exact ⟨_,rfl,ha (owner_some h)⟩

end OnlineMetricMatching.RunningTime.Paths
