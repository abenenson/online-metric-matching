module

public import OnlineMetricMatching.BelowCut.TreeService
public import OnlineMetricMatching.SplitCompetition.ChildCount
public import OnlineMetricMatching.SplitCompetition.FirstSeparation

/-!
# The hierarchy of recorded splits

A child remembers the current label and all labels above it. In particular,
agreement through a cut transfers that cut to the entire child. The same
cells define the hierarchy used for virtual service.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

/-- The geometric conclusions of the competition at fixed threshold and offset. -/
structure Geometry (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) : Prop where
  bottom : ∀ x, child k u σ N z 0 x = {x}
  diam : ∀ j ≤ L k, ∀ x y, together k u σ N z j x y → dist x y ≤ 8 * R j
  shared : ∀ j ≤ L k, ∀ x y, together k u σ N z j x y →
    ordinal k u σ j x = ordinal k u σ j y
  degree : ∀ j ≤ L k, ∀ x, ∀ v : ℝ, 1 ≤ v →
    (∀ y ∈ node k u σ N z j x, a k u j y ≤ v) →
    (((node k u σ N z j x).image (child k u σ N z j)).card : ℝ) ≤ exp (10*v)

lemma geometry (hk : Space k X) (hn : Valid k u σ N) (z : Colors) :
    Geometry k u σ N z where
  bottom := singleton_child hk hn z
  diam _ hj _ _ h := node_dist hk hn z hj h
  shared _ _ _ _ h := ordinal_eq h
  degree _ hj x _ hv ha := child_count hk hn z hj x hv ha

lemma child_mem : y ∈ child k u σ N z j x ↔
    ∀ i ∈ levels k, j ≤ i → label k u σ N z i x = label k u σ N z i y := by simp [child]

lemma child_eq (h : y ∈ child k u σ N z j x) :
    child k u σ N z j y = child k u σ N z j x := by
  ext t
  simp only [child_mem]
  exact ⟨fun a i hi hj ↦ (child_mem.mp h i hi hj).trans (a i hi hj),
    fun a i hi hj ↦ (child_mem.mp h i hi hj).symm.trans (a i hi hj)⟩

lemma cut_eq (h : y ∈ child k u σ N z c x) (hc : c ∈ levels k) :
    cut k u σ c x ↔ cut k u σ c y := by
  have he := congrArg (fun p ↦ p.1.2) (child_mem.mp h c hc le_rfl)
  simpa [label,group] using he

def tree (g : Geometry k u σ N z) : Tree.Hierarchy X where
  J := L k
  cell := child k u σ N z
  mem _ _ := child_mem.mpr fun _ _ _ ↦ rfl
  same _ _ _ := child_eq
  refine _ _ _ _ he := child_mem.mpr fun i hi hj ↦ child_mem.mp he i hi (by omega)
  bottom := g.bottom
  top x := by
    ext y
    exact iff_of_true (child_mem.mpr fun i hi hj ↦ by have := mem_range.mp hi; omega)
      (mem_univ _)

lemma together_iff (g : Geometry k u σ N z) : together k u σ N z j x y ↔
    (tree g).cell (j+1) x = (tree g).cell (j+1) y := by
  constructor
  · exact fun h ↦ (child_eq (child_mem.mpr h)).symm
  intro h
  exact child_mem.mp (show y ∈ (tree g).cell (j+1) x from h.symm ▸ (tree g).mem _ y)

lemma diameters (g : Geometry k u σ N z) : (tree g).Diameters 8 :=
  fun j hj x y h ↦ g.diam j hj x y ((together_iff g).mpr h)

lemma first_iff (g : Geometry k u σ N z) :
    first k u σ N z j x y ↔ j ∈ levels k ∧
      (tree g).cell (j+1) x = (tree g).cell (j+1) y ∧
      (tree g).cell j x ≠ (tree g).cell j y := by
  rw [first,together_iff g]
  refine and_congr_right fun hj ↦ and_congr_right fun ht ↦ not_congr ?_
  constructor
  · intro h
    apply Eq.symm
    apply child_eq
    exact child_mem.mpr fun i hi hji ↦ hji.eq_or_lt.elim
      (fun e ↦ e ▸ h) (fun he ↦ (together_iff g).mpr ht i hi he)
  intro h
  exact child_mem.mp (show y ∈ (tree g).cell j x from h.symm ▸ (tree g).mem _ y) j hj le_rfl

omit [MetricSpace X] in
lemma first_level {H : Tree.Hierarchy X} {l : ℕ} (hl : l ≤ H.J)
    (h : H.cell l x ≠ H.cell l y) :
    ∃ j ∈ Icc l H.J, H.cell (j+1) x = H.cell (j+1) y ∧ H.cell j x ≠ H.cell j y := by
  let S := (Icc l H.J).filter fun i ↦ H.cell i x ≠ H.cell i y
  have hm : l ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,h⟩
  have hn : S.Nonempty := ⟨_,hm⟩
  obtain ⟨hj,he⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨S.max' hn,hj,?_,he⟩
  obtain ⟨hl',hj'⟩ := mem_Icc.mp hj
  rcases hj'.eq_or_lt with heq|ht
  · rw [heq,H.top,H.top]
  by_contra hne
  exact (Nat.lt_succ_self _).not_ge (S.le_max' _ (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.le_succ_of_le hl',ht⟩,hne⟩))

omit [MetricSpace X] in
lemma same_lower {H : Tree.Hierarchy X} {l j : ℕ} (hj : j ≤ H.J+1)
    (hl : l ≤ j) (h : H.cell l x = H.cell l y) : H.cell j x = H.cell j y :=
  H.same _ _ _ (H.nested hj hl y (h ▸ H.mem _ x))

end OnlineMetricMatching.SegmentGuides.Online
