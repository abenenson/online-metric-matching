module

public import OnlineMetricMatching.RunningTime.TreeCommands.Recorded
public import OnlineMetricMatching.RunningTime.SiteRanks
public import OnlineMetricMatching.RunningTime.UniformCoins.RectangularLayout

/-!
# Interpreting the shared winner and tape layout

The group number and rank of the winning center determine the split
identifier. The least site rank in a cell equals the least copy label
in it, even when many copies share a site.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical
open SegmentGuides
open Scales (Space L levels)

variable {X : Type} [MetricSpace X] [Fintype X] {k : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {c : ℕ → X → X}

variable {S : Type} [Fintype S] {v : S → X} {T : ℕ}
  (hk : Space k X) (hn : Valid k u σ N) (hc : Chosen k u σ N z c)
  (e : Slots (hierarchy hk hn hc) T) (ω : Tape T)
  (hv : Surjective v) (f : S ≃ Fin (Fintype.card S)) (hcard : Fintype.card S ≤ k)

/-- Private service data for the actual winner scan. -/
def model : Data X S (Fintype.card S) T := ⟨hierarchy hk hn hc,e,ω,v,f,hv⟩

/-- Pack the group number and winning site rank as one natural. -/
def winnerID (k : ℕ) (u : ℝ) (σ : Offset k) (c : ℕ → X → X)
    (hv : Surjective v) (f : S ≃ Fin (Fintype.card S)) (j : ℕ) (x : X) :=
  groupNumber (group k u σ j x) * k + siteRank hv f (c j x)

include hcard in
lemma winnerID_eq (j : ℕ) (x y : X) :
    winnerID k u σ c hv f j x = winnerID k u σ c hv f j y ↔
    (group k u σ j x,c j x) = (group k u σ j y,c j y) := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Layout.pack_inj
      ((siteRank_lt hv f (c j x)).trans_le hcard)
      ((siteRank_lt hv f (c j y)).trans_le hcard) h
    exact Prod.ext (groupNumber_inj h₁) (siteRank_injective hv f h₂)
  intro h
  rw [winnerID,winnerID,(Prod.mk.inj h).1,(Prod.mk.inj h).2]

omit [MetricSpace X] [Fintype X] in
lemma site_of_rank (x : X) : v (f.symm ⟨_,siteRank_lt hv f x⟩) = x := by
  obtain ⟨i,hi,e⟩ := siteRank_spec hv f x
  rw [show (⟨_,siteRank_lt hv f x⟩ : Fin (Fintype.card S)) = f i from Fin.ext e.symm,
    Equiv.symm_apply_apply,hi]

omit [MetricSpace X] in
/-- First copy at the smallest-ranked site of a cell. -/
def representative (H : Hierarchy X) (hv : Surjective v) (f : S ≃ Fin (Fintype.card S))
    (l : ℕ) (i : Fin (Fintype.card S)) : Fin (Fintype.card S) :=
  ⟨_,siteRank_lt hv f (pickSite hv f (H.cell l (v (f.symm i))) ⟨_,H.mem _ _⟩)⟩

omit [MetricSpace X] in
lemma representative_inside (H : Hierarchy X) (l : ℕ) (i : Fin (Fintype.card S)) :
    H.cell l (v (f.symm (representative H hv f l i))) = H.cell l (v (f.symm i)) := by
  rw [representative,site_of_rank hv f]
  exact H.same _ _ _ (pickSite _ _ _ _).property

omit [MetricSpace X] in
lemma representative_least (H : Hierarchy X) (l : ℕ) (i j : Fin (Fintype.card S))
    (h : H.cell l (v (f.symm j)) = H.cell l (v (f.symm i))) :
    (representative H hv f l i).val ≤ j.val := by
  have hj : v (f.symm j) ∈ H.cell l (v (f.symm i)) := by rw [← h]; exact H.mem _ _
  exact (pickSite_min hv f _ _ _ hj).trans
    (by simpa using siteRank_le hv f (f.symm j))

/-- The table computed from ranked winners, with the rectangular tape stride. -/
def table (hcard : Fintype.card S ≤ k) : Table (model hk hn hc e ω hv f) where
  win j i := winnerID k u σ c hv f j (v (f.symm i))
  same l _ i j := by
    let H := hierarchy hk hn hc
    let x := v (f.symm i)
    let y := v (f.symm j)
    change H.cell l x = H.cell l y ↔ ∀ r < L k + 1, l ≤ r →
      winnerID k u σ c hv f r x = winnerID k u σ c hv f r y
    constructor
    · intro he r hr hl
      have hm : y ∈ H.cell l x := by rw [he]; exact H.mem _ _
      exact (winnerID_eq hv f hcard r x y).mpr
        (mem_recorded.mp hm r (mem_range.mpr hr) hl)
    intro hw
    apply Eq.symm
    apply H.same
    exact mem_recorded.mpr fun r hr hl ↦
      (winnerID_eq hv f hcard r x y).mp (hw r (mem_range.mp hr) hl)
  rep := representative (hierarchy hk hn hc) hv f
  inside l _ i := representative_inside hv f _ l i
  least l _ i j := representative_least hv f _ l i j
  width := Layout.stride k

lemma model_rank : (model hk hn hc e ω hv f).rank = f := by
  ext
  rfl

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
