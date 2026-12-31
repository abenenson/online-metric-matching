module

public import OnlineMetricMatching.RunningTime.GuideCommands.ScanCenters
public import OnlineMetricMatching.RunningTime.Geometry.CenterTables
public import OnlineMetricMatching.RunningTime.TreeCommands.Cached

/-!
# The deterministic winner from geometry rows

Enumerate the centers by their first local copy labels. Select the
least index among the nearest score minimizers. This definition depends
only on the input and color vector, so replays choose the same winner
regardless of the contents of scratch cells.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}
open Competition
namespace Winners
open Geometry (Input Tables addr stride)
open TreeCommands (Chosen winnerID)
variable {S : Type} [Fintype S] (D : Input k X S) (N : Nets X) (z : Colors)
  {s w : State} {ω : Tape t}

def listed (x : X) (j i : ℕ) : X :=
  let A := (D.net N x j).centers
  if h : i < A.card then ((D.listIndex A).symm ⟨i,h⟩).val else x

lemma listed_mem (i : ℕ) (hi : i < (D.net N x j).centers.card) :
    listed D N x j i ∈ (D.net N x j).centers := by
  simp only [listed,dite_eq_left hi]
  exact Subtype.property _

lemma position_listed (i : ℕ) (hi : i < (D.net N x j).centers.card) :
    D.position (D.net N x j).centers (listed D N x j i) = i := by
  simp only [listed,dite_eq_left hi]
  exact congrArg Fin.val ((D.listIndex (D.net N x j).centers).apply_symm_apply ⟨i,hi⟩)

def row (x : X) (j : ℕ) : Row where
  len := (D.net N x j).centers.card
  tag := groupNumber (D.key x j)
  color i := (D.net N x j).color (listed D N x j i)
  gap i := dist x (listed D N x j i) / R j

lemma models (x : X) (j : ℕ) :
    (row D N x j).Models k D.u D.σ N j x (listed D N x j) := by
  refine ⟨(card_le_univ _).trans D.space.size,rfl,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact listed_mem D N i (mem_range.mp hi)
  intro hy
  let A := (D.net N x j).centers
  let i := D.listIndex A ⟨y,hy⟩
  refine ⟨i.val,mem_range.mpr i.isLt,?_⟩
  have hi : i.val < (D.net N x j).centers.card := i.isLt
  simp only [listed,dite_eq_left hi]
  exact congrArg Subtype.val ((D.listIndex A).symm_apply_apply ⟨y,hy⟩)

lemma read (hs : Tables D N s) (x : X) (hj : j ≤ L k) :
    (row D N x j).Read s (D.header x j) := by
  have hh := hs.list x j hj
  refine ⟨Geometry.addr_large ..,hh.count,hh.key,?_,?_⟩
  · intro i hi
    have h := hh.color _ (listed_mem D N i hi)
    rw [position_listed D N i hi] at h
    exact h
  intro i hi
  have h := hh.distance _ (listed_mem D N i hi)
  rw [position_listed D N i hi] at h
  exact h

def scores (x : X) (j i : ℕ) := raw N z j (D.key x j) x (listed D N x j i)

def best (A : Row) (f : ℕ → ℝ) : ℕ :=
  if h : (range A.len).Nonempty then (exists_min_image _ (rowKey A f) h).choose else 0

lemma best_spec (A : Row) (f : ℕ → ℝ) (h : 0 < A.len) : A.Wins f A.len (best A f) := by
  have he : (range A.len).Nonempty := nonempty_range_iff.mpr h.ne'
  rw [best,dite_eq_left he]
  have hs := (exists_min_image _ (rowKey A f) he).choose_spec
  exact ⟨mem_range.mp hs.1,fun i hi ↦ hs.2 i (mem_range.mpr hi)⟩

def center (j : ℕ) (x : X) :=
  listed D N x j (best (row D N x j) (scores D N z x j))

theorem chosen (hv : Valid k D.u D.σ N) : Chosen k D.u D.σ N z (center D N z) := by
  intro j hj x
  have hm := models D N x j
  exact ⟨_,_,_,hm,winner_of_wins hm (fun _ _ ↦ rfl)
    (best_spec _ (scores D N z x j) (hm.positive hv hj)),rfl⟩

lemma ranked_eq (hv : Valid k D.u D.σ N) (hj : j ∈ levels k) {i : ℕ}
    (hi : rankedWinner k D.u D.σ N z j x (listed D N x j) (row D N x j).len i) :
    listed D N x j i = center D N z j x := by
  have hm := models D N x j
  have hb := winner_of_wins hm (z := z) (fun _ _ ↦ rfl)
    (best_spec _ (scores D N z x j) (hm.positive hv hj))
  have h₁ := hi.2.2 _ hb.1 hb.2.1
  have h₂ := hb.2.2 _ hi.1 hi.2.1
  have he := le_antisymm h₁.1 h₂.1
  exact congrArg _ (le_antisymm (h₁.2 he) (h₂.2 he.symm))

end Winners

end RAM

end OnlineMetricMatching.RunningTime
