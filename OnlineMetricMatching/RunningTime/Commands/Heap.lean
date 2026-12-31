module

public import OnlineMetricMatching.RunningTime.PathCommands.Augment

/-!
# Disjoint arrays for matching and replay

A layout specifies the bases of the live arrays and the outside cells
that must survive. A heap is a register and array view of a physical
machine state. The representation ignores natural scratch cell 1 and
the clock, while recording the query quota and draw cursor exactly.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM
open Finset Function

structure Layout where
  base : ℕ → ℕ
  active : ℕ → Prop
  width : ℕ
  cap : ℕ
  start : ∀ j, active j → 256 ≤ base j
  stop : ∀ j, active j → base j ≤ cap
  apart : ∀ i j, active i → active j → i ≠ j → base i + width ≤ base j ∨ base j + width ≤ base i
  keep : ℕ → Prop
  high : ∀ i, keep i → 256 ≤ i
  outside : ∀ i j, keep i → active j → i < base j ∨ base j + width ≤ i
  initial : State

structure Heap where
  n : ℕ → ℕ
  r : ℕ → ℝ
  N : ℕ → ℕ → ℕ
  R : ℕ → ℕ → ℝ

namespace Heap

def set (h : Heap) (d x : ℕ) := {h with n := update h.n d x}
def real (h : Heap) (d : ℕ) (x : ℝ) := {h with r := update h.r d x}
def put (h : Heap) (j i x : ℕ) := {h with N := update h.N j (update (h.N j) i x)}
def store (h : Heap) (j i : ℕ) (x : ℝ) := {h with R := update h.R j (update (h.R j) i x)}

def ofState (L : Layout) (s : State) : Heap :=
  ⟨s.nat,s.real,fun j i ↦ s.nat (L.base j + i),fun j i ↦ s.real (L.base j + i)⟩

end Heap

structure Rep (L : Layout) (h : Heap) (s : State) : Prop where
  n : ∀ i, i < 256 → i ≠ 1 → s.nat i = h.n i
  r : ∀ i, i < 256 → s.real i = h.r i
  N : ∀ j i, L.active j → i < L.width → s.nat (L.base j + i) = h.N j i
  R : ∀ j i, L.active j → i < L.width → s.real (L.base j + i) = h.R j i
  keep : ∀ i, L.keep i → s.nat i = L.initial.nat i ∧ s.real i = L.initial.real i
  rem : s.remaining = L.initial.remaining
  draws : s.draws = L.initial.draws

namespace Rep
variable {L : Layout} {s : State} {h : Heap}

lemma init (L : Layout) : Rep L (Heap.ofState L L.initial) L.initial :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨rfl,rfl⟩,rfl,rfl⟩

lemma tick (a : Rep L h s) : Rep L h s.tick :=
  ⟨a.n,a.r,a.N,a.R,a.keep,a.rem,a.draws⟩

lemma time (a : Rep L h s) (i : ℕ) : Rep L h (advance s i) :=
  ⟨a.n,a.r,a.N,a.R,a.keep,a.rem,a.draws⟩

lemma scratch (a : Rep L h s) (x : ℕ) : Rep L h (s.putN 1 x) := by
  refine ⟨fun i hi hu ↦ (update_of_ne hu _ _).trans (a.n i hi hu),a.r,?_,a.R,?_,a.rem,a.draws⟩
  · intro j i hj hi
    have := L.start j hj
    exact (update_of_ne (by omega : L.base j + i ≠ 1) _ _).trans (a.N j i hj hi)
  intro i hi
  have := L.high i hi
  exact ⟨(update_of_ne (by omega : i ≠ 1) _ _).trans (a.keep i hi).1,(a.keep i hi).2⟩

lemma set (a : Rep L h s) {d : ℕ} (hd : d < 256) (x : ℕ) :
    Rep L (h.set d x) (s.putN d x) := by
  refine ⟨?_,a.r,?_,a.R,?_,a.rem,a.draws⟩
  · intro i hi hu
    by_cases e : i = d
    · simp [State.putN,Heap.set,e]
    simp [State.putN,Heap.set,e,a.n i hi hu]
  · intro j i hj hi
    have := L.start j hj
    exact (update_of_ne (by omega : L.base j + i ≠ d) _ _).trans (a.N j i hj hi)
  intro i hi
  have := L.high i hi
  exact ⟨(update_of_ne (by omega : i ≠ d) _ _).trans (a.keep i hi).1,(a.keep i hi).2⟩

lemma real (a : Rep L h s) {d : ℕ} (hd : d < 256) (x : ℝ) :
    Rep L (h.real d x) (s.putR d x) := by
  refine ⟨a.n,?_,a.N,?_,?_,a.rem,a.draws⟩
  · intro i hi
    by_cases e : i = d
    · simp [State.putR,Heap.real,e]
    simp [State.putR,Heap.real,e,a.r i hi]
  · intro j i hj hi
    have := L.start j hj
    exact (update_of_ne (by omega : L.base j + i ≠ d) _ _).trans (a.R j i hj hi)
  intro i hi
  have := L.high i hi
  exact ⟨(a.keep i hi).1,(update_of_ne (by omega : i ≠ d) _ _).trans (a.keep i hi).2⟩

lemma put (a : Rep L h s) {j i : ℕ} (hj : L.active j) (hi : i < L.width) (x : ℕ) :
    Rep L (h.put j i x) (s.putN (L.base j + i) x) := by
  have := L.start j hj
  refine ⟨?_,a.r,?_,a.R,?_,a.rem,a.draws⟩
  · intro l hl hu
    exact (update_of_ne (by omega : l ≠ L.base j + i) _ _).trans (a.n l hl hu)
  · intro l m hl hm
    by_cases e : l = j
    · subst l
      by_cases g : m = i
      · simp [State.putN,Heap.put,g]
      simp [State.putN,Heap.put,g,a.N j m hj hm]
    have := L.apart l j hl hj e
    simp [State.putN,Heap.put,e,show L.base l + m ≠ L.base j + i by omega,a.N l m hl hm]
  intro l hl
  have := L.outside l j hl hj
  have ne : l ≠ L.base j + i := by omega
  exact ⟨(update_of_ne ne _ _).trans (a.keep l hl).1,(a.keep l hl).2⟩

lemma store (a : Rep L h s) {j i : ℕ} (hj : L.active j) (hi : i < L.width) (x : ℝ) :
    Rep L (h.store j i x) (s.putR (L.base j + i) x) := by
  have := L.start j hj
  refine ⟨a.n,?_,a.N,?_,?_,a.rem,a.draws⟩
  · intro l hl
    exact (update_of_ne (by omega : l ≠ L.base j + i) _ _).trans (a.r l hl)
  · intro l m hl hm
    by_cases e : l = j
    · subst l
      by_cases g : m = i
      · simp [State.putR,Heap.store,g]
      simp [State.putR,Heap.store,g,a.R j m hj hm]
    have := L.apart l j hl hj e
    simp [State.putR,Heap.store,e,show L.base l + m ≠ L.base j + i by omega,a.R l m hl hm]
  intro l hl
  have := L.outside l j hl hj
  have ne : l ≠ L.base j + i := by omega
  exact ⟨(a.keep l hl).1,(update_of_ne ne _ _).trans (a.keep l hl).2⟩

end Rep

end OnlineMetricMatching.RunningTime.RAM
