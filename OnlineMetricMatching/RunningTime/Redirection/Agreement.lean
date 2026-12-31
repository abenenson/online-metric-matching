module

public import OnlineMetricMatching.RunningTime.Redirection.Route

/-!
# Identification of the selected destination

The last mismatch is exactly the first separating split counted down
from the root. Thus the command selects the paper's highest eligible
guide even if the request is represented by a different copy of its
site. The comparison only uses equality of winning labels.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

namespace Route

variable {k T b M i j : ℕ} {p : Ports k T} {s t : State}

variable (D : Data b)

theorem Data.last_le (y : Fin b) (n : ℕ) : D.last y n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Data.last]; split <;> omega

theorem Data.last_iff (y : Fin b) (n j : ℕ) :
    D.last y n = j+1 ↔ j < n ∧ D.id j D.request ≠ D.id j y ∧
      ∀ i < n, j < i → D.id i D.request = D.id i y := by
  induction n with
  | zero => simp [Data.last]
  | succ n ih =>
    rw [Data.last]
    have hl := D.last_le y n
    split_ifs with e
    · rw [ih]
      constructor
      · rintro ⟨hj,he,h⟩
        refine ⟨by omega,he,fun i hi l ↦ ?_⟩
        rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hi
        · exact e
        exact h i hi l
      rintro ⟨hj,he,h⟩
      have : j ≠ n := by rintro rfl; contradiction
      exact ⟨by omega,he,fun i hi ↦ h i (by omega)⟩
    · constructor
      · intro h
        obtain rfl : n = j := by omega
        exact ⟨by omega,e,by intros; omega⟩
      rintro ⟨hj,_,h⟩
      have : ¬j < n := fun he ↦ e (h n (by omega) he)
      omega

lemma Data.pass_stable {l n : ℕ} (hl : l ≤ n)
    (ha : ∀ j, l ≤ j → j < n → D.last (D.destination j) D.height ≠ j+1) :
    D.pass n = D.pass l := by
  induction n,hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Data.pass,ite_eq_right (ha n hn (by omega))]
    exact ih fun j hj h ↦ ha j hj (by omega)

variable {X : Type}

def separate (H : ℕ) (tag : ℕ → X → ℕ) (j : ℕ) (x y : X) :=
  tag j x ≠ tag j y ∧ ∀ i < H, j < i → tag i x = tag i y

def direct (H : ℕ) (tag : ℕ → X → ℕ) (r : ℕ → X → ℕ) (y : ℕ → X) (x : X) :=
  let A := (range H).filter fun j ↦ separate H tag j x (y (r j x))
  if h : A.Nonempty then y (r (A.max' h) x) else x

theorem result_eq (v : Fin b → X) (tag r : ℕ → X → ℕ)
    (hi : ∀ j < D.height, ∀ a, D.id j a = tag j (v a))
    (hr : ∀ j < D.height, D.guide j = r j (v D.request)) :
    v D.result = direct D.height tag r (v ∘ D.target) (v D.request) := by
  let A := (range D.height).filter fun j ↦
    separate D.height tag j (v D.request) (v (D.target (r j (v D.request))))
  have hm (j : ℕ) : j ∈ A ↔ D.last (D.destination j) D.height = j+1 := by
    rw [mem_filter,mem_range,Data.last_iff]
    refine and_congr_right fun hj ↦ ?_
    simp only [Data.destination,hr j hj,separate,hi j hj]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun he ↦ by rw [hi i he,hi i he]
  change v (D.pass D.height) = if h : A.Nonempty then v (D.target (r (A.max' h) (v D.request)))
    else v D.request
  split_ifs with h
  · let j := A.max' h
    have hj : j ∈ A := max'_mem _ h
    have hl := mem_range.mp (mem_filter.mp hj).1
    have hs : D.pass D.height = D.pass (j+1) :=
      D.pass_stable hl fun l hlj _ he ↦ (not_le.mpr hlj) (le_max' A l ((hm l).2 he))
    rw [hs,Data.pass,ite_eq_left ((hm j).1 hj),Data.destination,hr j hl]
  · rw [D.pass_stable (Nat.zero_le _) (fun j _ _ e ↦ h ⟨j,(hm j).2 e⟩),Data.pass]

theorem direct_move [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k} {N : Nets X}
    {z : Colors} (tag : ℕ → X → ℕ)
    (he : ∀ j ∈ Scales.levels k, ∀ x y, tag j x = tag j y ↔ label k u σ N z j x = label k u σ N z j y)
    (y : ℕ → X) (x : X) :
    direct (L k+1) tag (ordinal k u σ) y x = move k u σ N z y x := by
  have ha : (range (L k+1)).filter (fun j ↦ separate (L k+1) tag j x (y (ordinal k u σ j x))) =
      (Scales.levels k).filter (SegmentGuides.eligible k u σ N z y x) := by
    apply filter_congr
    intro j hj
    change j ∈ Scales.levels k at hj
    simp only [separate,SegmentGuides.eligible,first,together,ne_eq,he j hj,hj,true_and]
    rw [and_comm]
    exact and_congr_left fun _ ↦ forall_congr' fun i ↦ by
      simp only [Scales.levels,mem_range]
      exact forall_congr' fun hi ↦ forall_congr' fun _ ↦ he i (mem_range.mpr hi) _ _
  unfold direct move
  simp only [ha]

end Route

end OnlineMetricMatching.RunningTime.RAM
